module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Multi-Attribute Verifiable Disclosure on `2^[K]`, Dimensional Phase Transition `K γ₁ > 1`, and Menu-Neologism Proofness

Standalone statement surface formalizing multi-attribute disclosure optimality, two-channel
comonotone covariance, the Verrecchia dimensional silence-pool phase transition `K γ₁ > 1`,
single-message neologism-proofness failure on `2^[2]`, and menu-neologism Bayesian pool equality
(companion preprint `doi:10.5281/zenodo.25430045`).
-/

namespace MultiattrDisclosure

open scoped BigOperators Classical

noncomputable def positiveMask {I : Type} [Fintype I] (w : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => 0 ≤ w i)

noncomputable def gain {I : Type} [Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, max (w i) 0

noncomputable def score {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (s : Finset I) : ℝ :=
  ∑ i, if i ∈ s then w i else 0

noncomputable def payoff {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (d : ℝ) (s : Finset I) : ℝ :=
  if s = ∅ then d else score w s

noncomputable def choice {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (d : ℝ) : Finset I :=
  if positiveMask w ≠ ∅ ∧ d ≤ gain w then positiveMask w else ∅

noncomputable def avg {J : Type} [Fintype J] (w f : J → ℝ) : ℝ :=
  ∑ i, w i * f i

noncomputable def MU2 (t : ℝ) : ℝ := 1 + 2 * t + t ^ 2 / 2
noncomputable def NU2 (t : ℝ) : ℝ := 2 * (t / 2 + t ^ 2 / 2) + (t ^ 2 / 2 + t ^ 3 / 3)
noncomputable def MU3 (t : ℝ) : ℝ := 1 + 3 * t + 3 * t ^ 2 / 2 + t ^ 3 / 6
noncomputable def NU3 (t : ℝ) : ℝ := 3 * (t / 2 + t ^ 2 / 2) + 3 * (t ^ 2 / 2 + t ^ 3 / 3) + (t ^ 3 / 4 + t ^ 4 / 8)
noncomputable def PU3 (t : ℝ) : ℝ := t ^ 3 + 6 * t ^ 2 - 12
noncomputable def PL2 (t : ℝ) : ℝ := 3 * t ^ 4 + 20 * t ^ 3 + 40 * t ^ 2 - 30

noncomputable def cutoffP : ℝ := (39 + Real.sqrt 3641) / 10
noncomputable def cutoffB : ℝ := 171 / 25

noncomputable def upperH (z : ℝ) : ℝ := min 7 (z - 19 / 5)
noncomputable def massM (z : ℝ) : ℝ :=
  if cutoffP < z then 7 + upperH z else 0
noncomputable def numN (z : ℝ) : ℝ :=
  if cutoffP < z then 63 + 11 * upperH z else 0

noncomputable def silenceMass (a w Q : ℝ) : ℝ :=
  (1 - w) * massM (Q - a) + w * massM (Q - cutoffB)

noncomputable def silenceNumerator (a w Q : ℝ) : ℝ :=
  (1 - w) * (numN (Q - a) + a * massM (Q - a)) +
    w * (numN (Q - cutoffB) + 10 * massM (Q - cutoffB))

def Optimal {S : Type} (P C : S → ℝ) (s : S) : Prop :=
  ∀ r : S, P r - C r ≤ P s - C s

def Improves {S : Type} (A B : S → ℝ) (s : S) : Prop := A s < B s

def NoBoundaryTie {S : Type} (A B C : S → ℝ) (b : S) : Prop :=
  ∀ s, B s - C s = B b - C b → Improves A B b → Improves A B s

def Pool {Θ S : Type} (σ : Θ → S) (s : S) : Set Θ := {t | σ t = s}

def StrictPool {Θ S : Type} (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S) (s : S) : Set Θ :=
  {t | b t = s ∧ A (a t) - C t (a t) < B (b t) - C t (b t)}


/-- Optimal hard multi-attribute disclosure on `2^I`: `choice w d` maximizes sender payoff with
minimal disclosed subset cardinality and characterizes silence (`choice w d = ∅`). -/
theorem hard_disclosure_optimal_and_silence {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (d : ℝ) (hd : 0 ≤ d) :
    (∀ s : Finset I, payoff w d s ≤ payoff w d (choice w d) ∧
      (payoff w d s = payoff w d (choice w d) → s.card ≤ (choice w d).card)) ∧
    (choice w d = ∅ ↔ (∀ i, w i < 0) ∨ gain w < d) := by
  sorry

/-- Discrete two-channel FKG/Harris covariance nonnegativity and strict positivity criterion. -/
theorem two_channel_covariance_nonneg {J : Type} [Fintype J]
    (w f g j : J → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hc : ∀ i, f i * g i ≤ j i) (hord : ∀ i k, 0 ≤ (f i - f k) * (g i - g k)) :
    0 ≤ avg w j - avg w f * avg w g ∧
    (0 < avg w j - avg w f * avg w g ↔
      0 < avg w (fun i => j i - f i * g i) ∨
      0 < avg w (fun i => f i * g i) - avg w f * avg w g) := by
  sorry

/-- **Dimensional Phase Transition of the Silence Pool (`K γ₁ > 1`)**: for `K = 2` uniform
attributes (`K γ₁ = 1`), `NU2 t < t * MU2 t` for all `t > 0` (full unraveling), whereas for
`K = 3` uniform (`K γ₁ = 3/2 > 1`) and `K = 2` linear (`K γ₁ = 4/3 > 1`) shell fixed-point
equations admit unique positive roots `t₃* ∈ (32/25, 129/100)` and `t₂* ∈ (73/100, 731/1000)`. -/
theorem verrecchia_dimensional_phase_transition :
    (∀ t : ℝ, 0 < t → NU2 t < t * MU2 t) ∧
    (∃ t : ℝ, 32 / 25 < t ∧ t < 129 / 100 ∧ PU3 t = 0 ∧ NU3 t = t * MU3 t ∧
      ∀ y : ℝ, 0 < y → PU3 y = 0 → y = t) ∧
    (∃ t : ℝ, 73 / 100 < t ∧ t < 731 / 1000 ∧ PL2 t = 0 ∧
      ∀ y : ℝ, 0 < y → PL2 y = 0 → y = t) := by
  sorry

/-- **Failure of Single-Message Neologism-Proofness on `2^[2]`**: with exact quadratic threshold
`5 p² - 39 p - 106 = 0` (`p = (39 + √3641)/10`), every nonempty silence pool on both the
`(1, 13/20)` and `(0, 137/200)` mixtures has strictly negative neologism gap `< 0`. -/
theorem single_neologism_failure_on_hypercube :
    5 * cutoffP ^ 2 - 39 * cutoffP - 106 = 0 ∧
    (∀ Q : ℝ, 0 < silenceMass 1 (13 / 20) Q →
      silenceNumerator 1 (13 / 20) Q / silenceMass 1 (13 / 20) Q - Q < 0) ∧
    (∀ Q : ℝ, 0 < silenceMass 0 (137 / 200) Q →
      silenceNumerator 0 (137 / 200) Q / silenceMass 0 (137 / 200) Q - Q < 0) := by
  sorry

/-- **Menu-Neologism Pool Equality & Bayesian Price Invariance**: under `A ≤ B` and
`NoBoundaryTie`, strict self-selection coincides with `Pool b s` at every improved menu item
`A s < B s`, preserving any Bayesian mean functional `mean (StrictPool ...) = B s`. -/
theorem menu_neologism_pool_equality_and_bayes {Θ S : Type}
    (A B : S → ℝ) (C : Θ → S → ℝ) (a b : Θ → S) (mean : Set Θ → ℝ)
    (hdom : ∀ s, A s ≤ B s)
    (ha : ∀ t, Optimal A (C t) (a t))
    (hb : ∀ t, Optimal B (C t) (b t))
    (hnt : ∀ t, NoBoundaryTie A B (C t) (b t))
    (s : S) (hs : Improves A B s)
    (hprice : mean (Pool b s) = B s) :
    StrictPool A B C a b s = Pool b s ∧
    mean (StrictPool A B C a b s) = B s := by
  sorry

end MultiattrDisclosure
