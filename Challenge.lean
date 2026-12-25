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

/-! ### II. Differentiable I.I.D. Attribute Laws, Silence-Pool Equilibrium & Origin-Slope Operators -/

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

def maskPayoff (L : IIDData) (n : ℕ) (x : Fin n → ℝ) (P_sil : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then P_sil else ∑ i ∈ S, (x i - L.c) + ∑ _i ∈ Sᶜ, L.p

def excessSum (L : IIDData) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, max 0 (x i - τ L)

def SilencePrefers (L : IIDData) (n : ℕ) (x : Fin n → ℝ) (P_sil : ℝ) : Prop :=
  ∀ S : Finset (Fin n), maskPayoff L n x P_sil S ≤ maskPayoff L n x P_sil ∅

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

def physPhi (L : IIDData) (n : ℕ) (δ : ℝ) : ℝ :=
  physExcess L n δ / physMass L n δ

def IsSilenceEquilibrium (L : IIDData) (n : ℕ) (P_sil : ℝ) : Prop :=
  (n : ℝ) * L.p ≤ P_sil ∧ P_sil = (n : ℝ) * L.p + physPhi L n (P_sil - (n : ℝ) * L.p)

def Flat (L : IIDData) : Prop :=
  L.p / τ L = 1 / 2 ∧ L.c / τ L = 1 / 2 ∧ ∀ z, rho L z = 1

def Unravels (L : IIDData) (n : ℕ) : Prop :=
  ∀ δ ∈ Set.Ioc (0 : ℝ) (L.B - τ L), phi L n δ < δ

def PositiveFixedPoint (L : IIDData) (n : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Set.Ioo (0 : ℝ) (L.B - τ L) ∧ phi L n δ = δ

def PU3 (t : ℝ) : ℝ := t ^ 3 + 6 * t ^ 2 - 12
def PL2 (t : ℝ) : ℝ := 3 * t ^ 4 + 20 * t ^ 3 + 40 * t ^ 2 - 30

/-! ### III. Unified Single-Game `2^[2]` Verifiable Disclosure & Bayesian Menu Stability -/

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

/-! #### Unified 4-Mask Verifiable Disclosure Game (`TwoAttrGameData` on `FourMask = Bool × Bool`) -/

abbrev FourMask : Type := Bool × Bool
def maskEmpty : FourMask := (false, false)
def maskAttr1 : FourMask := (true, false)
def maskAttr2 : FourMask := (false, true)
def maskBoth : FourMask := (true, true)

structure TwoAttrGameData (Θ : Type*) where
  weight : Θ → ℝ
  val1 : Θ → ℝ
  val2 : Θ → ℝ
  cost1 : Θ → ℝ
  cost2 : Θ → ℝ

def TwoAttrGameData.totalVal {Θ : Type*} (G : TwoAttrGameData Θ) (t : Θ) : ℝ :=
  G.val1 t + G.val2 t

def TwoAttrGameData.cost {Θ : Type*} (G : TwoAttrGameData Θ) (t : Θ) (m : FourMask) : ℝ :=
  (if m.1 then G.cost1 t else 0) + (if m.2 then G.cost2 t else 0)

def TwoAttrGameData.cert {Θ : Type*} (G : TwoAttrGameData Θ) (t : Θ)
    (m : FourMask) : Option ℝ × Option ℝ :=
  (if m.1 then some (G.val1 t) else none, if m.2 then some (G.val2 t) else none)

def TwoAttrGameData.payoff {Θ : Type*} (G : TwoAttrGameData Θ)
    (P : FourMask → Option ℝ × Option ℝ → ℝ) (t : Θ) (m : FourMask) : ℝ :=
  P m (G.cert t m) - G.cost t m

structure IsStrictPBE4 {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGameData Θ) (σ : Θ → FourMask)
    (P : FourMask → Option ℝ × Option ℝ → ℝ) : Prop where
  weight_pos : ∀ t, 0 < G.weight t
  sender_opt : ∀ t m, m ≠ σ t → G.payoff P t m < G.payoff P t (σ t)
  on_path_bayes : ∀ (m : FourMask) (c : Option ℝ × Option ℝ),
    let pool := Finset.univ.filter (fun t => σ t = m ∧ G.cert t m = c)
    pool.Nonempty → ∑ t ∈ pool, G.weight t * (P m c - G.totalVal t) = 0
  supported_beliefs : ∀ (m : FourMask) (c : Option ℝ × Option ℝ),
    (∃ t, G.cert t m = c) →
    ∃ I : Finset Θ, I.Nonempty ∧ (∀ t ∈ I, G.cert t m = c) ∧
      ∑ t ∈ I, G.weight t * (P m c - G.totalVal t) = 0

def IsCredibleNeologism4 {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (G : TwoAttrGameData Θ) (U_base : Θ → ℝ)
    (m : FourMask) (c : Option ℝ × Option ℝ) (p : ℝ) (I : Finset Θ) : Prop :=
  I.Nonempty ∧
  (∀ t ∈ I, G.cert t m = c) ∧
  (∀ t ∈ I, U_base t ≤ p - G.cost t m) ∧
  (∀ t : Θ, G.cert t m = c → U_base t < p - G.cost t m → t ∈ I) ∧
  (∃ t ∈ I, U_base t < p - G.cost t m) ∧
  0 ≤ ∑ t ∈ I, G.weight t * (G.totalVal t - p)

abbrev CarbonBox : Type := Fin 3 × Fin 2

def carbonGame4 (a c₂ : ℝ) : TwoAttrGameData CarbonBox where
  weight t := if t.2.val = 0 then (63 : ℝ) / 20 else (137 : ℝ) / 20 - a
  val1 t := if t.1.val = 0 then 9 else 11
  val2 t := if t.2.val = 0 then a else 10
  cost1 t := if t.1.val = 0 then 100 else if t.1.val = 1 then 4 else (1 : ℝ) / 2
  cost2 _ := c₂

def carbonBaseStrat4 (t : CarbonBox) : FourMask :=
  if t.1.val = 2 then
    if t.2.val = 0 then maskAttr1 else maskBoth
  else
    if t.2.val = 0 then maskEmpty else maskAttr2

def carbonMenuStrat4 (t : CarbonBox) : FourMask :=
  if t.1.val = 2 then maskAttr1 else maskEmpty

def carbonBasePrice4 (a : ℝ) (m : FourMask) (c : Option ℝ × Option ℝ) : ℝ :=
  match m, c with
  | (false, false), _ => 10 + a
  | (true, false), (some v1, _) => v1 + a
  | (true, false), (none, _) => 10 + a
  | (false, true), (_, some v2) => 10 + v2
  | (false, true), (_, none) => 10 + a
  | (true, true), (some v1, some v2) => v1 + v2
  | (true, true), _ => 10 + a

def carbonMenuPrice4 (m : FourMask) (c : Option ℝ × Option ℝ) : ℝ :=
  match m, c with
  | (false, false), _ => 10 + (137 : ℝ) / 20
  | (true, false), (some v1, _) => v1 + (137 : ℝ) / 20
  | (true, false), (none, _) => 10 + (137 : ℝ) / 20
  | (false, true), (_, some v2) => 10 + v2
  | (false, true), (_, none) => 10 + (137 : ℝ) / 20
  | (true, true), (some v1, some v2) => v1 + v2
  | (true, true), _ => 10 + (137 : ℝ) / 20

end CarbonUnified

end

/-- **Costly Multi-Attribute PBE Unraveling, Subadditive Bundle-Game Failure & 3-Atom Mixed-PBE Dichotomy**:
(1) for every finite multi-attribute verifiable disclosure game `G : Game k T` (`[Fintype T]`) and
skeptical floor `Floor G p`, full unraveling `σ ≡ univ` forms a `PBE` **if and only if** `Marginal G p`;
(2) `maskCost` on `2^[2]` satisfies `maskCost ∅ = 0`, subadditivity `maskCost (s ∪ t) ≤ maskCost s + maskCost t`,
and strict bundle discount `maskCost univ < maskCost {0} + maskCost {1}`, yet full unraveling fails on
`subadditiveBundleGame` (`¬ ∃ P, PBE subadditiveBundleGame P (fun _ => univ)`); and
(3) in the 3-atom costly disclosure game `ThreeAtom`, strictly positive priors `π` admit a strictly
mixed equilibrium `ThreeAtom.MixedPBE π` **if and only if** `2 * π 0 < π 1 ∨ 5 * π 0 + 2 * π 1 < π 2`
(ruling out `ThreeAtom.MixedPBE (fun _ => 1 / 3)`). -/
theorem costly_disclosure_pbe_unraveling_subadditive_and_three_atom_games
    {k : ℕ} {T : Type} [Fintype T] (G : Game k T) (p : Menu k T) (h : Floor G p) :
    (PBE G p (fun _ => Finset.univ) ↔ Marginal G p) ∧
    ((∃ P, PBE G P (fun _ => Finset.univ)) ↔ Marginal G p) ∧
    (maskCost ∅ = 0 ∧
      (∀ s t, maskCost (s ∪ t) ≤ maskCost s + maskCost t) ∧
      maskCost Finset.univ < maskCost {0} + maskCost {1}) ∧
    (¬ ∃ P, PBE subadditiveBundleGame P (fun _ => Finset.univ)) ∧
    (∀ π : Fin 3 → ℚ, 0 < π 0 → 0 < π 1 → 0 < π 2 →
      (ThreeAtom.MixedPBE π ↔
        2 * π 0 < π 1 ∨ 5 * π 0 + 2 * π 1 < π 2)) ∧
    ¬ ThreeAtom.MixedPBE (fun _ => 1 / 3) := by
  sorry

/-- **Unconditional `n`-Attribute Verrecchia Origin-Slope Identity `φ'(0) = γ_n`, Silence-Equilibrium Characterization & Concrete `[0, 10]^K` Laws**:
(1) **Unconditional General Slope & Silence-Equilibrium Theorem**: for **every** valid differentiable i.i.d. law
`IsValidIID L` and **every** `n : ℕ` (without assuming continuity, `φ(0) = 0`, derivative formulas, or endpoint bounds):
- sender silence preference across all `2^n` subset masks is characterized by `SilencePrefers L n x (n * L.p + δ) ↔ excessSum L n x ≤ δ` (`δ ≥ 0`),
- the normalized `silenceIntegral` operator `phi L n` agrees with the clamped physical silence operator `physPhi L n` on `δ ≤ L.B - τ L`,
- `phi L n 0 = 0`, `physPhi L n 0 = 0`, **`HasDerivAt (phi L n) (gamma L n) 0`**, and **`HasDerivAt (physPhi L n) (gamma L n) 0`** hold unconditionally,
- for `1 ≤ n`, terminal contraction `physPhi L n (n * (L.B - L.p)) < n * (L.B - L.p)` holds automatically, and **`1 < gamma L n` unconditionally implies an interior Bayesian silence equilibrium `IsSilenceEquilibrium L n (n * L.p + δ)` with `0 < δ < n * (L.B - L.p)`** (as well as `PositiveFixedPoint L n δ` on `(0, L.B - τ L)` whenever `phi L n (L.B - τ L) < L.B - τ L`, paired with an explicit valid uniform counterexample at weak equality `phi L 3 (L.B - τ L) = L.B - τ L`); and
(2) **Three Concrete `[0, 10]^K` FTC Evaluations**: evaluates `silenceIntegral` on `U` (`K = 2` critical `γ = 1` unraveling; `K = 3` supercritical `γ = 3/2` unique fixed point `PU3 r = 0`) and `linearLaw` (`K = 2` supercritical `γ = 4/3` unique fixed point `PL2 r = 0`). -/
theorem verrecchia_ftc_phase_transition_and_three_concrete_laws :
    (∀ (L : IIDData) (n : ℕ),
      IsValidIID L →
      (∀ (x : Fin n → ℝ) (δ : ℝ), 0 ≤ δ →
        (SilencePrefers L n x ((n : ℝ) * L.p + δ) ↔ excessSum L n x ≤ δ)) ∧
      (∀ δ ≤ L.B - τ L, phi L n δ = physPhi L n δ) ∧
      phi L n 0 = 0 ∧
      physPhi L n 0 = 0 ∧
      HasDerivAt (phi L n) (gamma L n) 0 ∧
      HasDerivAt (physPhi L n) (gamma L n) 0 ∧
      (1 ≤ n → physPhi L n ((n : ℝ) * (L.B - L.p)) < (n : ℝ) * (L.B - L.p)) ∧
      (1 ≤ n → 1 < gamma L n →
        ∃ δ : ℝ, 0 < δ ∧ δ < (n : ℝ) * (L.B - L.p) ∧
          IsSilenceEquilibrium L n ((n : ℝ) * L.p + δ)) ∧
      (1 < gamma L n → phi L n (L.B - τ L) < L.B - τ L →
        ∃ δ, PositiveFixedPoint L n δ)) ∧
    (∃ L : IIDData,
      IsValidIID L ∧
      Flat L ∧
      1 < gamma L 3 ∧
      phi L 3 0 = 0 ∧
      HasDerivAt (phi L 3) (gamma L 3) 0 ∧
      phi L 3 (L.B - τ L) = L.B - τ L ∧
      ¬ ∃ δ, PositiveFixedPoint L 3 δ) ∧
    IsValidIID U ∧
    IsValidIID linearLaw ∧
    (gamma U 2 = 1 ∧
      phi U 2 0 = 0 ∧
      HasDerivAt (phi U 2) (gamma U 2) 0 ∧
      Unravels U 2 ∧
      ¬ ∃ δ, PositiveFixedPoint U 2 δ) ∧
    (gamma U 3 = 3 / 2 ∧
      phi U 3 0 = 0 ∧
      HasDerivAt (phi U 3) (gamma U 3) 0 ∧
      phi U 3 (U.B - τ U) < U.B - τ U ∧
      ¬ Unravels U 3 ∧
      (∃! δ, PositiveFixedPoint U 3 δ) ∧
      ∃ r ∈ Set.Ioo (1283 / 1000 : ℝ) (1284 / 1000),
        PU3 r = 0 ∧
        PositiveFixedPoint U 3 (τ U * r) ∧
        ∀ δ : ℝ, 0 < δ →
          (phi U 3 δ = δ ↔ δ = τ U * r)) ∧
    (gamma linearLaw 2 = 4 / 3 ∧
      phi linearLaw 2 0 = 0 ∧
      HasDerivAt (phi linearLaw 2) (gamma linearLaw 2) 0 ∧
      phi linearLaw 2 (linearLaw.B - τ linearLaw) <
        linearLaw.B - τ linearLaw ∧
      ¬ Unravels linearLaw 2 ∧
      (∃! δ, PositiveFixedPoint linearLaw 2 δ) ∧
      ∃ r ∈ Set.Ioo (730 / 1000 : ℝ) (731 / 1000),
        PL2 r = 0 ∧
        PositiveFixedPoint linearLaw 2 (τ linearLaw * r) ∧
        ∀ δ : ℝ, 0 < δ →
          (phi linearLaw 2 δ = δ ↔ δ = τ linearLaw * r)) := by
  sorry

/-- **Unified Single-Game `2^[2]` Verifiable Disclosure Resolution: Baseline Strict PBE, Complete 4-Mask Farrell Neologism Failure & Strictly Improving 2-Item Menu Equilibrium in the Same Game**:
(1) in **one single 4-mask verifiable disclosure game `G = CarbonUnified.carbonGame4 a c₂`** (`0 ≤ a ≤ 1`,
`63 / 20 < c₂ < 199 / 60` over `CarbonBox = Fin 3 × Fin 2` with masks `FourMask = Bool × Bool` and
additive verifiable mask costs `G.cost t m`):
- `(carbonBaseStrat4, carbonBasePrice4 a)` is a **strict Perfect Bayesian Equilibrium (`IsStrictPBE4`)** of `G` in which **all four masks** (`maskEmpty, maskAttr1, maskAttr2, maskBoth`) are actively used on path (`∀ m : FourMask, ∃ t, carbonBaseStrat4 t = m`),
- relative to that exact baseline equilibrium payoff profile `U_base(t) = G.payoff (carbonBasePrice4 a) t (carbonBaseStrat4 t)`, **every single-message Farrell neologism `(m, c, p, I)` fails credibility across all four masks `m : FourMask`** (`¬ IsCredibleNeologism4 G U_base m c p I`),
- yet inside **the exact same game `G`** (with identical types, weights, valuations, and mask costs `G.cost`), the **2-item menu strategy `(carbonMenuStrat4, carbonMenuPrice4)`** (supported on `{maskEmpty, maskAttr1}`) is a **verified `IsStrictPBE4`** of `G` that **strictly increases the equilibrium payoff of every sender type `t : CarbonBox`** (`∀ t, G.payoff P_base t (carbonBaseStrat4 t) < G.payoff P_menu t (carbonMenuStrat4 t)`) and strictly increases ex-ante sender welfare; and
(2) general Bayesian `MenuStability` (`NoBoundaryTie → StrictPool = Pool`) holds across arbitrary finite type spaces, with `tieA`/`tieB` proving sharpness when `NoBoundaryTie` is dropped. -/
theorem unified_carbon_game_farrell_failure_and_menu_equilibrium :
    (∀ (a c₂ : ℝ), 0 ≤ a → a ≤ 1 → (63 : ℝ) / 20 < c₂ → c₂ < (199 : ℝ) / 60 →
      let G := CarbonUnified.carbonGame4 a c₂
      let P_base := CarbonUnified.carbonBasePrice4 a
      let P_menu := CarbonUnified.carbonMenuPrice4
      CarbonUnified.IsStrictPBE4 G CarbonUnified.carbonBaseStrat4 P_base ∧
      (∀ m : CarbonUnified.FourMask, ∃ t, CarbonUnified.carbonBaseStrat4 t = m) ∧
      (∀ (m : CarbonUnified.FourMask) (c : Option ℝ × Option ℝ) (p : ℝ)
          (I : Finset CarbonUnified.CarbonBox),
        ¬ CarbonUnified.IsCredibleNeologism4 G
            (fun t => G.payoff P_base t (CarbonUnified.carbonBaseStrat4 t)) m c p I) ∧
      (∀ t, CarbonUnified.carbonMenuStrat4 t = CarbonUnified.maskEmpty ∨
            CarbonUnified.carbonMenuStrat4 t = CarbonUnified.maskAttr1) ∧
      CarbonUnified.IsStrictPBE4 G CarbonUnified.carbonMenuStrat4 P_menu ∧
      (∀ t, G.payoff P_base t (CarbonUnified.carbonBaseStrat4 t) <
            G.payoff P_menu t (CarbonUnified.carbonMenuStrat4 t)) ∧
      (∑ t : CarbonUnified.CarbonBox,
          G.weight t * G.payoff P_base t (CarbonUnified.carbonBaseStrat4 t) <
       ∑ t : CarbonUnified.CarbonBox,
          G.weight t * G.payoff P_menu t (CarbonUnified.carbonMenuStrat4 t))) ∧
    CarbonUnified.MenuStability ∧
    ((∀ s, CarbonUnified.tieA s ≤ CarbonUnified.tieB s) ∧
      CarbonUnified.Optimal CarbonUnified.tieA (fun _ => 0) 2 ∧
      CarbonUnified.Optimal CarbonUnified.tieB (fun _ => 0) 1 ∧
      CarbonUnified.Improves CarbonUnified.tieA CarbonUnified.tieB 1 ∧
      CarbonUnified.StrictPool CarbonUnified.tieA CarbonUnified.tieB
        (fun (_ : PUnit) (_ : Fin 3) => 0) (fun _ => 2) (fun _ => 1) 1 ≠
        CarbonUnified.Pool (fun (_ : PUnit) => (1 : Fin 3)) 1) := by
  sorry

end MultiattrDisclosure
