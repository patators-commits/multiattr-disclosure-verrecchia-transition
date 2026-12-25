module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace MultiattrDisclosure

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical

/-! ### I. Finite Multi-Attribute Verifiable Disclosure, Subadditive Bundle Game & 3-Atom Game -/

abbrev Mask (k : ℕ) := Finset (Fin k)

structure Game (k : ℕ) (T : Type) where
  weight : T → ℝ
  val : T → Fin k → ℝ
  cost : Mask k → ℝ
  positive : ∀ t, 0 < weight t

section FiniteGameDefs
variable {k : ℕ} {T : Type}

def Total (v : T → Fin k → ℝ) (t : T) : ℝ :=
  ∑ i, v t i

def Same (v : T → Fin k → ℝ) (s : Mask k) (t u : T) : Prop :=
  ∀ i ∈ s, v t i = v u i

def Clear [Fintype T] (w V : T → ℝ) (A : T → Prop) (q : ℝ) : Prop :=
  (∑ t, if A t then w t * (V t - q) else 0) = 0

abbrev Menu (k : ℕ) (T : Type) := T → Mask k → ℝ

def net (c : Mask k → ℝ) (P : Menu k T) (t : T) (s : Mask k) : ℝ :=
  P t s - c s

def Pool (v : T → Fin k → ℝ) (C : T → Mask k)
    (t : T) (s : Mask k) : Set T :=
  {u | C u = s ∧ Same v s t u}

structure IsBayesianMenuEquilibrium [Fintype T]
    (w : T → ℝ) (v : T → Fin k → ℝ) (c : Mask k → ℝ)
    (P : Menu k T) (C : T → Mask k) : Prop where
  coherent : ∀ t u s, Same v s t u → P t s = P u s
  supported : ∀ t s, ∃ u z,
    Same v s t u ∧ Same v s t z ∧
      Total v u ≤ P t s ∧ P t s ≤ Total v z
  optimal : ∀ t s, net c P t s ≤ net c P t (C t)
  bayes : ∀ t, Clear w (Total v) (fun u => u ∈ Pool v C t (C t)) (P t (C t))

def PBE [Fintype T] (G : Game k T) (P : Menu k T) (C : T → Mask k) : Prop :=
  IsBayesianMenuEquilibrium G.weight G.val G.cost P C

structure Floor (G : Game k T) (p : Menu k T) : Prop where
  coherent : ∀ t u s, Same G.val s t u → p t s = p u s
  attained : ∀ t s, ∃ u, Same G.val s t u ∧ Total G.val u = p t s
  lower : ∀ t s u, Same G.val s t u → p t s ≤ Total G.val u

def Marginal (G : Game k T) (p : Menu k T) : Prop :=
  ∀ t s, G.cost Finset.univ - G.cost s ≤ Total G.val t - p t s

end FiniteGameDefs

def bundleCost (x y : ℝ) : ℝ := (x + y) / 5 + 9 * min x y / 10

def maskCost (s : Mask 2) : ℝ :=
  bundleCost 1 1 -
    bundleCost (if 0 ∈ s then 0 else 1) (if 1 ∈ s then 0 else 1)

def subadditiveBundleGame : Game 2 (Fin 2 × Fin 2) where
  weight := fun _ => 1 / 4
  val := fun t i => if i = 0 then (t.1.val : ℝ) else (t.2.val : ℝ)
  cost := maskCost
  positive := fun _ => div_pos zero_lt_one four_pos

namespace ThreeAtom

structure BestReply (v s P : ℚ) : Prop where
  nonneg : 0 ≤ s
  le_one : s ≤ 1
  silent : 0 < s → v - 1 ≤ P
  disclose : s < 1 → P ≤ v - 1

structure IsPBE (π : Fin 3 → ℚ) (x y z P : ℚ) : Prop where
  br₀ : BestReply 1 x P
  br₁ : BestReply 4 y P
  br₂ : BestReply 7 z P
  bayes : P * (π 0 * x + π 1 * y + π 2 * z) =
    π 0 * x * 1 + π 1 * y * 4 + π 2 * z * 7

def MixedPBE (π : Fin 3 → ℚ) : Prop :=
  ∃ x y z P, IsPBE π x y z P ∧
    ((0 < x ∧ x < 1) ∨ (0 < y ∧ y < 1) ∨ (0 < z ∧ z < 1))

end ThreeAtom

/-! ### II. Differentiable I.I.D. Attribute Laws, Oriented Silence Integrals & Concrete Models -/

structure IIDData where
  B : ℝ
  p : ℝ
  c : ℝ
  F : ℝ → ℝ
  f : ℝ → ℝ

structure IsValidIID (L : IIDData) : Prop where
  p_pos : 0 < L.p
  c_pos : 0 < L.c
  threshold_lt : L.p + L.c < L.B
  cdf_zero : L.F 0 = 0
  cdf_top : L.F L.B = 1
  cdf_pos : 0 < L.F (L.p + L.c)
  density_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) L.B, 0 ≤ L.f x
  density_cont : Continuous L.f
  derivative : ∀ x ∈ Set.Icc (0 : ℝ) L.B, HasDerivAt L.F (L.f x) x
  centered : (∫ x in (0 : ℝ)..(L.p + L.c), (x - L.p) * L.f x) = 0

def τ (L : IIDData) : ℝ := L.p + L.c

def gamma (L : IIDData) (n : ℕ) : ℝ :=
  (n : ℝ) * L.c * L.f (τ L) / L.F (τ L)

def uniformData (B p : ℝ) : IIDData where
  B := B
  p := p
  c := p
  F := fun x => x / B
  f := fun _ => 1 / B

def U : IIDData := uniformData 10 2

def linearLaw : IIDData where
  B := 10
  p := 8 / 3
  c := 4 / 3
  F := fun x => x ^ 2 / 100
  f := fun x => x / 50

def rho (L : IIDData) (z : ℝ) : ℝ :=
  τ L * L.f (τ L * z) / L.F (τ L)

def silenceIntegral (L : IIDData) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, t, a, b => a * 1 - b * t
  | n + 1, t, a, b =>
      (∫ z in (0 : ℝ)..1,
        silenceIntegral L n t (a + b * (z - L.p / τ L)) b * rho L z) +
      (∫ u in (0 : ℝ)..t,
        silenceIntegral L n u (a + b * (L.c / τ L)) b * rho L (1 + t - u))

def mass (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  silenceIntegral L n (δ / τ L) 1 0

def numerator (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  τ L * silenceIntegral L n (δ / τ L) (δ / τ L) 1

def phi (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  numerator L n δ / mass L n δ

def Flat (L : IIDData) : Prop :=
  L.p / τ L = 1 / 2 ∧ L.c / τ L = 1 / 2 ∧ ∀ z, rho L z = 1

def Unravels (L : IIDData) (n : ℕ) : Prop :=
  ∀ δ ∈ Set.Ioc (0 : ℝ) (L.B - τ L), phi L n δ < δ

def PositiveFixedPoint (L : IIDData) (n : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Set.Ioo (0 : ℝ) (L.B - τ L) ∧ phi L n δ = δ

def PU3 (t : ℝ) : ℝ := t ^ 3 + 6 * t ^ 2 - 12
def PL2 (t : ℝ) : ℝ := 3 * t ^ 4 + 20 * t ^ 3 + 40 * t ^ 2 - 30

/-! ### III. Unified `2^[2]` Carbon Disclosure Model (`CarbonUnified`) -/

namespace CarbonUnified

def CarbonParams (a w : ℝ) : Prop :=
  (a = 1 ∧ w = 13 / 20) ∨ (a = 0 ∧ w = 137 / 200)

structure CarbonInstance where
  a : ℝ
  w : ℝ
  c₂ : ℝ
  params : CarbonParams a w

def cutoffP : ℝ := (39 + Real.sqrt 3641) / 10
def cutoffB : ℝ := 171 / 25
def priorTarget : ℝ := 137 / 20
def deviationGain (a w c₂ y : ℝ) : ℝ := y - c₂ - ((1 - w) * a + w * 10)
def NoProfitableRevealY (a w c₂ : ℝ) : Prop :=
  ∀ y, (y = a ∨ y = 10) → deviationGain a w c₂ y ≤ 0
def lengthBelow (t : ℝ) : ℝ := min 7 (max 0 (t - 1 / 5))
def upperH (z : ℝ) : ℝ := min 7 (z - 19 / 5)
def massM (z : ℝ) : ℝ := if cutoffP < z then 7 + upperH z else 0
def numN (z : ℝ) : ℝ := if cutoffP < z then 63 + 11 * upperH z else 0
def silenceMass (a w Q : ℝ) : ℝ :=
  (1 - w) * massM (Q - a) + w * massM (Q - cutoffB)
def silenceNumerator (a w Q : ℝ) : ℝ :=
  (1 - w) * (numN (Q - a) + a * massM (Q - a)) +
  w * (numN (Q - cutoffB) + 10 * massM (Q - cutoffB))
def hits (x u q : ℝ) : ℝ :=
  if u < q then lengthBelow (q - u + x - cutoffP) else 0
def partialMass (a w x q : ℝ) : ℝ :=
  (1 - w) * hits x a q + w * hits x cutoffB q
def partialNumerator (a w x q : ℝ) : ℝ :=
  (1 - w) * (a * hits x a q) + w * (10 * hits x cutoffB q)
def CredibleSilenceNeologism (a w Q : ℝ) : Prop :=
  0 < silenceMass a w Q ∧ Q ≤ silenceNumerator a w Q / silenceMass a w Q
def CredibleCoord1Neologism (a w x q : ℝ) : Prop :=
  (x = 9 ∨ x = 11) ∧ 0 < partialMass a w x q ∧
    q ≤ partialNumerator a w x q / partialMass a w x q
def CredibleCoord2Neologism (r q : ℝ) : Prop :=
  0 ≤ r ∧ 0 < massM (q - r) ∧ q ≤ numN (q - r) / massM (q - r)
def CredibleFullNeologism (x y c d U Q : ℝ) : Prop :=
  x + y - (c + d) ≤ U ∧ U < Q - (c + d) ∧ Q ≤ x + y

def Optimal {S : Type} (P C : S → ℝ) (s : S) : Prop :=
  ∀ r, P r - C r ≤ P s - C s
def Improves {S : Type} (A B : S → ℝ) (s : S) : Prop := A s < B s
def NoBoundaryTie {S : Type} (A B C : S → ℝ) (b : S) : Prop :=
  ∀ s, B s - C s = B b - C b → Improves A B b → Improves A B s
def Pool {Θ S : Type} (b : Θ → S) (s : S) : Set Θ := {t | b t = s}
def StrictPool {Θ S : Type} (A B : S → ℝ) (C : Θ → S → ℝ)
    (a b : Θ → S) (s : S) : Set Θ :=
  {t | b t = s ∧ A (a t) - C t (a t) < B (b t) - C t (b t)}
def bayesPoolMean {Θ : Type} [Fintype Θ] (w v : Θ → ℝ) (E : Set Θ) : ℝ :=
  (∑ t : Θ, if t ∈ E then w t * v t else 0) /
  (∑ t : Θ, if t ∈ E then w t else 0)
def IsBayesianMenuEquilibrium {Θ S : Type} [Fintype Θ] (w v : Θ → ℝ)
    (C : Θ → S → ℝ) (B : S → ℝ) (b : Θ → S) : Prop :=
  (∀ t, Optimal B (C t) (b t)) ∧
    ∀ s, (Pool b s).Nonempty → bayesPoolMean w v (Pool b s) = B s
def MenuStability : Prop :=
  ∀ {Θ S : Type} [Fintype Θ] (w v : Θ → ℝ) (A B : S → ℝ)
    (C : Θ → S → ℝ) (a b : Θ → S), (∀ s, A s ≤ B s) →
    (∀ t, Optimal A (C t) (a t)) → IsBayesianMenuEquilibrium w v C B b →
    (∀ t, NoBoundaryTie A B (C t) (b t)) →
    ∀ s, Improves A B s → (Pool b s).Nonempty →
      (StrictPool A B C a b s).Nonempty ∧ StrictPool A B C a b s = Pool b s ∧
      bayesPoolMean w v (StrictPool A B C a b s) = B s

abbrev CarbonType := Fin 3 × Bool
def carbonRegionMass (i : Fin 3) : ℝ :=
  if i = 0 then 7 else if i = 1 then cutoffP - 19 / 5 else 54 / 5 - cutoffP
def carbonRegionX1 (i : Fin 3) : ℝ := if i = 0 then 9 else 11
def carbonWeight (_a w : ℝ) (t : CarbonType) : ℝ :=
  carbonRegionMass t.1 * (if t.2 then w else 1 - w)
def carbonVal (a : ℝ) (t : CarbonType) : ℝ := carbonRegionX1 t.1 + (if t.2 then 10 else a)
def carbonMenuCost (t : CarbonType) (s : Fin 2) : ℝ :=
  if s = 0 then 0 else if t.1 = 0 then 100 else if t.1 = 1 then 4 else 1 / 2
def menu (k : ℝ) (s : Fin 2) : ℝ := (if s = 0 then cutoffP else 11) + k
def carbonBaseMenu : Fin 2 → ℝ := menu cutoffB
def carbonPoolMenu : Fin 2 → ℝ := menu priorTarget
def carbonMenuChoice (t : CarbonType) : Fin 2 := if t.1 = 2 then 1 else 0
def tieA (s : Fin 3) : ℝ := if s = 2 then -1 else -2
def tieB (s : Fin 3) : ℝ := if s = 0 then -2 else -1

end CarbonUnified

end

end MultiattrDisclosure
