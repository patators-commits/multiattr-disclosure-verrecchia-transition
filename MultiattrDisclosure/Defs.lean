module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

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

end MultiattrDisclosure
