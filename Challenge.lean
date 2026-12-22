module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Multi-Attribute Verifiable Disclosure on `2^[K]`: PBE Unraveling, the `K γ₁ > 1` Verrecchia Phase Transition, and Bayesian Menu-Neologism Equilibria

Standalone statement surface formalizing `K`-attribute Perfect Bayesian Equilibrium (`PBE`)
unraveling via skeptical floor pricing, the measure-theoretic Verrecchia silence-pool phase
transition `K γ₁ > 1` and shell dichotomy, 4-channel failure of Farrell single-message neologisms
on `2^[2]`, and constructive finite-prior Bayesian menu-neologism resolution (`doi:10.5281/zenodo.25430045`).
-/

namespace MultiattrDisclosure

open MeasureTheory
open scoped BigOperators Classical

abbrev Mask (K : ℕ) := Finset (Fin K)

structure Game (K : ℕ) (Θ : Type) [Fintype Θ] where
  x : Θ → Fin K → ℝ
  cost : Θ → Mask K → ℝ
  weight : Θ → ℝ
  weight_pos : ∀ t, 0 < weight t
  weight_sum : ∑ t, weight t = 1

noncomputable def gameValue {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (t : Θ) : ℝ := ∑ i, G.x t i
def Same {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (s : Mask K) (t u : Θ) : Prop := ∀ i ∈ s, G.x t i = G.x u i
abbrev Price (K : ℕ) (Θ : Type) := Θ → Mask K → ℝ
def Public {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (P : Price K Θ) : Prop := ∀ t u s, Same G s t u → P t s = P u s

def Feasible {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (P : Price K Θ) : Prop :=
  ∀ t s, ∃ l h : Θ, Same G s t l ∧ Same G s t h ∧ gameValue G l ≤ P t s ∧ P t s ≤ gameValue G h

def Best {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (P : Price K Θ) (t : Θ) (a : Mask K) : Prop :=
  ∀ s : Mask K, P t s - G.cost t s ≤ P t a - G.cost t a ∧
    (P t s - G.cost t s = P t a - G.cost t a → s.card ≤ a.card)

def Bayes {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (P : Price K Θ) (σ : Θ → Mask K) : Prop :=
  ∀ t s, (∑ u : Θ, if σ u = s ∧ Same G s t u then G.weight u * (gameValue G u - P t s) else 0) = 0

def PBE {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (P : Price K Θ) (σ : Θ → Mask K) : Prop :=
  Public G P ∧ Feasible G P ∧ Bayes G P σ ∧ ∀ t, Best G P t (σ t)

structure Floor {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (p : Price K Θ) : Prop where
  attained : ∀ t s, ∃ u, Same G s t u ∧ gameValue G u = p t s
  lower : ∀ t s u, Same G s t u → p t s ≤ gameValue G u

def Marginal {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ) (p : Price K Θ) : Prop :=
  ∀ t s, s ≠ Finset.univ → p t s - G.cost t s ≤ gameValue G t - G.cost t Finset.univ

noncomputable def positiveMask {I : Type} [Fintype I] (w : I → ℝ) : Finset I := Finset.univ.filter (fun i => 0 ≤ w i)
noncomputable def gain {I : Type} [Fintype I] (w : I → ℝ) : ℝ := ∑ i, max (w i) 0
noncomputable def score {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (s : Finset I) : ℝ := ∑ i, if i ∈ s then w i else 0
noncomputable def payoff {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (d : ℝ) (s : Finset I) : ℝ := if s = ∅ then d else score w s
noncomputable def choice {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (d : ℝ) : Finset I :=
  if positiveMask w ≠ ∅ ∧ d ≤ gain w then positiveMask w else ∅
noncomputable def flatPrice {I : Type} [Fintype I] [DecidableEq I] (x p : I → ℝ) (s : Finset I) : ℝ := ∑ i, if i ∈ s then x i else p i
noncomputable def bundleCost (x y : ℝ) : ℝ := (x + y) / 5 + 9 * min x y / 10

def ThreeAtomSystem (s q h l : ℝ) : Prop :=
  0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ l ∧ l ≤ 1 ∧ 4 ≤ q ∧
  s * (8 + (1 - h) + (1 - l)) = 8 + 10 * (1 - h) + 4 * (1 - l) ∧
  q * (h + l) = 10 * h + 4 * l ∧ (s < q → h = 1) ∧ l = (if s ≤ q - 7 then 1 else 0)

structure Law (Ω : Type) [MeasurableSpace Ω] (K : ℕ) where
  μ : Measure Ω
  x : Ω → Fin K → ℝ
  p : ℝ
  c : ℝ
  F : ℝ
  f : ℝ
  c_pos : 0 < c
  F_pos : 0 < F
  F_lt : F < 1

noncomputable def W {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (ω : Ω) (i : Fin K) : ℝ := L.x ω i - L.p - L.c
def silent {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (δ : ℝ) : Set Ω := {ω | choice (W L ω) δ = ∅}
noncomputable def mass {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (δ : ℝ) : ℝ := (∫ _ω in silent L δ, (1 : ℝ) ∂L.μ) / L.F ^ K
noncomputable def numerator {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (δ : ℝ) : ℝ := (∫ ω in silent L δ, (∑ i, (L.x ω i - L.p)) ∂L.μ) / L.F ^ K
noncomputable def phi {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (δ : ℝ) : ℝ := numerator L δ / mass L δ
noncomputable def bundlePrice {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (δ : ℝ) : ℝ := (K : ℝ) * L.p + δ
noncomputable def band {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (i : Fin K) (δ : ℝ) : ℝ :=
  ∫ _ω in {ω | 0 ≤ W L ω i ∧ W L ω i < δ}, (1 : ℝ) ∂L.μ

structure Regular {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (i : Fin K) : Prop where
  mass_zero : mass L 0 = 1
  numerator_zero : numerator L 0 = 0
  mass_deriv : ∃ m : ℝ, HasDerivWithinAt (mass L) m (Set.Ioi 0) 0
  band_deriv : HasDerivWithinAt (band L i) L.f (Set.Ioi 0) 0
  remainder_deriv : HasDerivWithinAt (fun δ => numerator L δ - ((K : ℝ) * L.c / L.F) * band L i δ) 0 (Set.Ioi 0) 0
  continuous : Continuous (phi L)
  mass_pos : ∀ δ, 0 < δ → 0 < mass L δ
  upper : ∃ B : ℝ, ∀ δ, 0 < δ → phi L δ ≤ B

structure ShellBridge {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (M N : ℝ → ℝ) (τ cap : ℝ) : Prop where
  tau_pos : 0 < τ
  cap_pos : 0 < cap
  mass_formula : ∀ t, 0 < t → t ≤ cap → mass L (τ * t) = M t
  numerator_formula : ∀ t, 0 < t → t ≤ cap → numerator L (τ * t) = τ * N t

noncomputable def MU2 (t : ℝ) : ℝ := 1 + 2 * t + t ^ 2 / 2
noncomputable def NU2 (t : ℝ) : ℝ := 2 * (t / 2 + t ^ 2 / 2) + (t ^ 2 / 2 + t ^ 3 / 3)
noncomputable def MU3 (t : ℝ) : ℝ := 1 + 3 * t + 3 * t ^ 2 / 2 + t ^ 3 / 6
noncomputable def NU3 (t : ℝ) : ℝ := 3 * (t / 2 + t ^ 2 / 2) + 3 * (t ^ 2 / 2 + t ^ 3 / 3) + (t ^ 3 / 4 + t ^ 4 / 8)
noncomputable def oneMass (t : ℝ) : ℝ := 2 * t + t ^ 2
noncomputable def oneMoment (t : ℝ) : ℝ := t ^ 2 + 2 * t ^ 3 / 3
noncomputable def twoMass (t : ℝ) : ℝ := 2 * t ^ 2 + 4 * t ^ 3 / 3 + t ^ 4 / 6
noncomputable def twoMoment (t : ℝ) : ℝ := 4 * t ^ 3 / 3 + t ^ 4 + 2 * t ^ 5 / 15
noncomputable def ML2 (t : ℝ) : ℝ := 1 + 2 * oneMass t + twoMass t
noncomputable def NL2 (t : ℝ) : ℝ := 2 * (oneMass t / 3 + oneMoment t) + 2 * twoMass t / 3 + twoMoment t
noncomputable def PU3 (t : ℝ) : ℝ := t ^ 3 + 6 * t ^ 2 - 12
noncomputable def PL2 (t : ℝ) : ℝ := 3 * t ^ 4 + 20 * t ^ 3 + 40 * t ^ 2 - 30

def Carbon (a w : ℝ) : Prop := (a = 1 ∧ w = 13 / 20) ∨ (a = 0 ∧ w = 137 / 200)
noncomputable def cutoffP : ℝ := (39 + Real.sqrt 3641) / 10
noncomputable def cutoffB : ℝ := 171 / 25
noncomputable def priorTarget : ℝ := 137 / 20
noncomputable def lowCost (a : ℝ) : ℝ := if a = 0 then 0 else 79 / 25
noncomputable def lengthBelow (t : ℝ) : ℝ := min 7 (max 0 (t - 1 / 5))
noncomputable def upperH (z : ℝ) : ℝ := min 7 (z - 19 / 5)
noncomputable def massM (z : ℝ) : ℝ := if cutoffP < z then 7 + upperH z else 0
noncomputable def numN (z : ℝ) : ℝ := if cutoffP < z then 63 + 11 * upperH z else 0
noncomputable def silenceMass (a w Q : ℝ) : ℝ := (1 - w) * massM (Q - a) + w * massM (Q - cutoffB)
noncomputable def silenceNumerator (a w Q : ℝ) : ℝ :=
  (1 - w) * (numN (Q - a) + a * massM (Q - a)) + w * (numN (Q - cutoffB) + 10 * massM (Q - cutoffB))
noncomputable def hits (x u q : ℝ) : ℝ := if u < q then lengthBelow (q - u + x - cutoffP) else 0
noncomputable def partialMass (a w x q : ℝ) : ℝ := (1 - w) * hits x a q + w * hits x cutoffB q
noncomputable def partialNumerator (a w x q : ℝ) : ℝ := (1 - w) * (a * hits x a q) + w * (10 * hits x cutoffB q)

def CredibleSilenceNeologism (a w Q : ℝ) : Prop := 0 < silenceMass a w Q ∧ Q ≤ silenceNumerator a w Q / silenceMass a w Q
def CredibleCoord1Neologism (a w x₁ q : ℝ) : Prop :=
  (x₁ = 9 ∨ x₁ = 11) ∧ 0 < partialMass a w x₁ q ∧ q ≤ partialNumerator a w x₁ q / partialMass a w x₁ q
def CredibleCoord2Neologism (r q : ℝ) : Prop := 0 ≤ r ∧ 0 < massM (q - r) ∧ q ≤ numN (q - r) / massM (q - r)
def CredibleFullNeologism (x₁ x₂ c₁ c₂ U Q : ℝ) : Prop := x₁ + x₂ - (c₁ + c₂) ≤ U ∧ U < Q - (c₁ + c₂) ∧ Q ≤ x₁ + x₂

def Optimal {S : Type} (P C : S → ℝ) (s : S) : Prop := ∀ r : S, P r - C r ≤ P s - C s
def Improves {S : Type} (A B : S → ℝ) (s : S) : Prop := A s < B s
def NoBoundaryTie {S : Type} (A B C : S → ℝ) (b : S) : Prop := ∀ s, B s - C s = B b - C b → Improves A B b → Improves A B s
def Pool {Θ S : Type} (σ : Θ → S) (s : S) : Set Θ := {t | σ t = s}
def StrictPool {Θ S : Type} (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S) (s : S) : Set Θ :=
  {t | b t = s ∧ A (a t) - C t (a t) < B (b t) - C t (b t)}

noncomputable def bayesPoolMean {Θ : Type} [Fintype Θ] (weight val : Θ → ℝ) (E : Set Θ) : ℝ :=
  (∑ t : Θ, if t ∈ E then weight t * val t else 0) / (∑ t : Θ, if t ∈ E then weight t else 0)

def IsBayesianMenuEquilibrium {Θ S : Type} [Fintype Θ] (weight val : Θ → ℝ) (C : Θ → S → ℝ) (B : S → ℝ) (b : Θ → S) : Prop :=
  (∀ t : Θ, Optimal B (C t) (b t)) ∧ ∀ s : S, (Pool b s).Nonempty → bayesPoolMean weight val (Pool b s) = B s

abbrev CarbonType := Fin 3 × Bool
noncomputable def carbonRegionMass : Fin 3 → ℝ | 0 => 7 | 1 => cutoffP - 19 / 5 | 2 => 54 / 5 - cutoffP
noncomputable def carbonRegionX1 : Fin 3 → ℝ | 0 => 9 | 1 => 11 | 2 => 11
noncomputable def carbonWeight (a w : ℝ) (t : CarbonType) : ℝ := let _ := a; carbonRegionMass t.1 * (if t.2 then w else 1 - w)
noncomputable def carbonVal (a : ℝ) (t : CarbonType) : ℝ := carbonRegionX1 t.1 + (if t.2 then 10 else a)
noncomputable def carbonMenuCost (t : CarbonType) (s : Fin 2) : ℝ :=
  if s = 0 then 0 else match t.1 with | 0 => 100 | 1 => 4 | 2 => 1 / 2
noncomputable def carbonBaseMenu : Fin 2 → ℝ | 0 => cutoffP + cutoffB | 1 => 11 + cutoffB
noncomputable def carbonPoolMenu : Fin 2 → ℝ | 0 => cutoffP + priorTarget | 1 => 11 + priorTarget
def carbonMenuChoice (t : CarbonType) : Fin 2 := if t.1 = 2 then 1 else 0
noncomputable def tieA (s : Fin 3) : ℝ := if s = 2 then -1 else -2
noncomputable def tieB (s : Fin 3) : ℝ := if s = 0 then -2 else -1

/-- **Verifiable Disclosure PBE Unraveling, Flat-Price Decomposition & Costly Obstructions**:
Grossman–Hart–Milgrom skeptical floor existence, full-unraveling `PBE` iff `Marginal`, flat-price
maximal-subset optimality (`s.card ≤ (choice w d).card` on ties) vs. subadditive `bundleCost`
unraveling failure on `2^[2]`, and 3-atom costly disclosure equilibrium non-existence. -/
theorem verifiable_disclosure_pbe_unraveling_and_obstructions :
    (∀ {K : ℕ} {Θ : Type} [Fintype Θ] (G : Game K Θ),
      (∃ p : Price K Θ, Floor G p) ∧
      ∀ p : Price K Θ, Floor G p → ((∃ P : Price K Θ, PBE G P (fun _ => Finset.univ)) ↔ Marginal G p)) ∧
    (∀ {I : Type} [Fintype I] [DecidableEq I] (x p c : I → ℝ) (c₀ d : ℝ), 0 ≤ d →
      (∀ s : Finset I, flatPrice x p s - (c₀ + ∑ i, if i ∈ s then c i else 0) =
        (∑ i, p i) - c₀ + score (fun i => x i - p i - c i) s) ∧
      (∀ s : Finset I,
        payoff (fun i => x i - p i - c i) d s ≤ payoff (fun i => x i - p i - c i) d (choice (fun i => x i - p i - c i) d) ∧
        (payoff (fun i => x i - p i - c i) d s = payoff (fun i => x i - p i - c i) d (choice (fun i => x i - p i - c i) d) →
          s.card ≤ (choice (fun i => x i - p i - c i) d).card)) ∧
      (choice (fun i => x i - p i - c i) d = ∅ ↔ (∀ i, x i - p i - c i < 0) ∨ gain (fun i => x i - p i - c i) < d)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → x + y - bundleCost x y < 4 / 5 * max x y) ∧
    ¬ ∃ s q h l : ℝ, ThreeAtomSystem s q h l := by
  sorry

/-- **Verrecchia General `(K, γ₁)` Phase Transition & Model-Level Shell Dichotomy**:
interior Bayesian silence fixed point `phi L δ = δ` (`δ > 0`) whenever `1 < K * c * f / F`,
contrasted via `ShellBridge` across `K = 2` uniform (`phi L2 δ < δ` for all `δ > 0`, unraveling)
versus unique interior fixed points `phi L (τ * t*) = τ * t*` for `K = 3` uniform and `K = 2` linear. -/
theorem verrecchia_general_k_gamma_phase_transition_and_shell_dichotomy :
    (∀ {Ω : Type} [MeasurableSpace Ω] {K : ℕ} (L : Law Ω K) (i : Fin K),
      Regular L i → 1 < (K : ℝ) * L.c * L.f / L.F →
      ∃ δ : ℝ, 0 < δ ∧ 0 < mass L δ ∧ phi L δ = δ ∧ numerator L δ = δ * mass L δ ∧ (K : ℝ) * L.p < bundlePrice L δ) ∧
    ((∀ k : ℕ, 1 < (k : ℝ) * (1 / 2) ↔ 3 ≤ k) ∧ (1 : ℝ) < 2 * (2 / 3)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (L2 : Law Ω 2) {τ cap : ℝ},
      ShellBridge L2 MU2 NU2 τ cap → (∀ t, cap < t → phi L2 (τ * t) ≤ τ * cap) →
      (∀ t : ℝ, 0 < t → phi L2 (τ * t) < τ * t) ∧ (∀ δ : ℝ, 0 < δ → phi L2 δ ≠ δ)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (L3 : Law Ω 3) {τ cap : ℝ},
      ShellBridge L3 MU3 NU3 τ cap → 129 / 100 ≤ cap →
      ∃ t : ℝ, 32 / 25 < t ∧ t < 129 / 100 ∧ PU3 t = 0 ∧ phi L3 (τ * t) = τ * t ∧
        ∀ y : ℝ, 0 < y → y ≤ cap → phi L3 (τ * y) = τ * y → y = t) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (L2' : Law Ω 2) {τ cap : ℝ},
      ShellBridge L2' ML2 NL2 τ cap → 731 / 1000 ≤ cap →
      ∃ t : ℝ, 73 / 100 < t ∧ t < 731 / 1000 ∧ PL2 t = 0 ∧ phi L2' (τ * t) = τ * t ∧
        ∀ y : ℝ, 0 < y → y ≤ cap → phi L2' (τ * y) = τ * y → y = t) := by
  sorry

/-- **Baseline `2^[2]` Disclosure Equilibrium & 4-Channel Failure of Farrell Single-Message Neologisms**:
Bayesian silence consistency at `cutoffP = (39 + √3641)/10`, complete impossibility of credible
single-message neologisms across all four channels `∅, {1}, {2}, {1, 2}`, and zero infimum gap. -/
theorem hypercube_baseline_equilibrium_and_four_channel_neologism_failure :
    (5 * cutoffP ^ 2 - 39 * cutoffP - 106 = 0 ∧
      63 + 11 * (cutoffP - 19 / 5) = cutoffP * (7 + (cutoffP - 19 / 5))) ∧
    (∀ a w : ℝ, Carbon a w →
      (1 - w) * a + w * 10 = priorTarget ∧ max a (a - lowCost a) = a ∧ max a (10 - 79 / 25) = cutoffB ∧
      a < cutoffB ∧ cutoffB < priorTarget ∧
      (∀ Q : ℝ, ¬ CredibleSilenceNeologism a w Q) ∧
      (∀ x₁ q : ℝ, ¬ CredibleCoord1Neologism a w x₁ q) ∧
      (∀ x₂ c₂ price₂ q : ℝ, ¬ CredibleCoord2Neologism (max price₂ (x₂ - c₂) + c₂ - x₂) q) ∧
      (∀ x₁ x₂ c₁ c₂ U Q : ℝ, ¬ CredibleFullNeologism x₁ x₂ c₁ c₂ U Q)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < partialMass 0 (137 / 200) 11 q ∧
      -ε < partialNumerator 0 (137 / 200) 11 q / partialMass 0 (137 / 200) 11 q - q ∧
      partialNumerator 0 (137 / 200) 11 q / partialMass 0 (137 / 200) 11 q - q < 0) := by
  sorry

/-- **Bayesian Menu-Neologism Stability, Constructive `2^[2]` Carbon Menu Resolution & Tie Sharpness**:
`StrictPool = Pool` and `bayesPoolMean` preservation under `NoBoundaryTie`, verified 6-type 2-item
`IsBayesianMenuEquilibrium` resolving the `2^[2]` Carbon inefficiency, and boundary-tie sharpness. -/
theorem bayesian_menu_neologism_stability_and_carbon_resolution :
    (∀ {Θ S : Type} [Fintype Θ] (weight val : Θ → ℝ) (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S),
      (∀ s, A s ≤ B s) → (∀ t, Optimal A (C t) (a t)) →
      IsBayesianMenuEquilibrium weight val C B b → (∀ t, NoBoundaryTie A B (C t) (b t)) →
      ∀ s : S, Improves A B s → (Pool b s).Nonempty →
        (StrictPool A B C a b s).Nonempty ∧ StrictPool A B C a b s = Pool b s ∧
        bayesPoolMean weight val (StrictPool A B C a b s) = B s) ∧
    (∀ a w : ℝ, Carbon a w →
      (∀ t : CarbonType, 0 < carbonWeight a w t) ∧
      (∀ s : Fin 2, Improves carbonBaseMenu carbonPoolMenu s) ∧
      (∀ t : CarbonType, Optimal carbonBaseMenu (carbonMenuCost t) (carbonMenuChoice t)) ∧
      IsBayesianMenuEquilibrium (carbonWeight a w) (carbonVal a) carbonMenuCost carbonPoolMenu carbonMenuChoice ∧
      (∀ t : CarbonType, NoBoundaryTie carbonBaseMenu carbonPoolMenu (carbonMenuCost t) (carbonMenuChoice t)) ∧
      (∀ s : Fin 2,
        (StrictPool carbonBaseMenu carbonPoolMenu carbonMenuCost carbonMenuChoice carbonMenuChoice s).Nonempty ∧
        bayesPoolMean (carbonWeight a w) (carbonVal a)
          (StrictPool carbonBaseMenu carbonPoolMenu carbonMenuCost carbonMenuChoice carbonMenuChoice s) = carbonPoolMenu s)) ∧
    ((∀ s : Fin 3, tieA s ≤ tieB s) ∧ Optimal tieA (fun _ => 0) 2 ∧ Optimal tieB (fun _ => 0) 1 ∧
      Improves tieA tieB 1 ∧
      StrictPool tieA tieB (fun (_ : PUnit) (_ : Fin 3) => 0) (fun _ => 2) (fun _ => 1) 1 ≠
        Pool (fun (_ : PUnit) => (1 : Fin 3)) 1) := by
  sorry

end MultiattrDisclosure
