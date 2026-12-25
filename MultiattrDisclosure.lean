module

public import MultiattrDisclosure.Defs
public import MultiattrDisclosure.Core
public import MultiattrDisclosure.UpgradeProofs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace MultiattrDisclosure

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical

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

section Sec1
variable {k : ℕ} {T : Type}
lemma same_refl (v : T → Fin k → ℝ) (s : Mask k) (t : T) :
    Same v s t t := fun _ _ => rfl

lemma same_full {v : T → Fin k → ℝ} {t u : T}
    (h : Same v Finset.univ t u) :
    Total v t = Total v u := by
  have e : v t = v u :=
    funext fun i => h i (Finset.mem_univ i)
  unfold Total
  rw [e]

















lemma floor_full {G : Game k T} {p : Menu k T}
    (h : Floor G p) (t : T) :
    p t Finset.univ = Total G.val t := by
  obtain ⟨u, hu, he⟩ := h.attained t Finset.univ
  exact he.symm.trans (same_full hu).symm

lemma full_price [Fintype T] {G : Game k T} {P : Menu k T}
    {C : T → Mask k} (h : PBE G P C) (t : T) :
    P t Finset.univ = Total G.val t := by
  obtain ⟨u, z, hu, hz, hl, hh⟩ := h.supported t Finset.univ
  rw [← same_full hu] at hl
  rw [← same_full hz] at hh
  exact le_antisymm hh hl

theorem unraveling [Fintype T] (G : Game k T) (p : Menu k T)
    (h : Floor G p) :
    (PBE G p (fun _ => Finset.univ) ↔ Marginal G p) ∧
    ((∃ P, PBE G P (fun _ => Finset.univ)) ↔ Marginal G p) := by
  have necessary : ∀ P, PBE G P (fun _ => Finset.univ) → Marginal G p := by
    intro P hp t s
    obtain ⟨u, z, hu, _, hl, _⟩ := hp.supported t s
    have hlo := h.lower t s u hu
    have ho := hp.optimal t s
    unfold net at ho
    rw [full_price hp t] at ho
    linarith
  have sufficient : Marginal G p → PBE G p (fun _ => Finset.univ) := by
    intro hm
    refine ⟨h.coherent, ?_, ?_, ?_⟩
    · intro t s
      obtain ⟨u, hu, he⟩ := h.attained t s
      exact ⟨u, t, hu, same_refl _ _ _, he.le,
        h.lower t s t (same_refl _ _ _)⟩
    · intro t s
      unfold net
      rw [floor_full h]
      linarith [hm t s]
    · intro t
      unfold Clear
      apply Finset.sum_eq_zero
      intro u _
      split
      · rename_i hu
        have hs : Same G.val Finset.univ t u := hu.2
        rw [floor_full h, same_full hs, sub_self, mul_zero]
      · rfl
  exact ⟨⟨necessary p, sufficient⟩,
    ⟨fun ⟨P, hp⟩ => necessary P hp, fun hm => ⟨p, sufficient hm⟩⟩⟩

lemma four_masks (s : Mask 2) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ s
  · by_cases h1 : (1 : Fin 2) ∈ s
    · right; right; right
      ext i
      fin_cases i <;> simp [h0, h1]
    · right; left
      ext i
      fin_cases i <;> simp [h0, h1]
  · by_cases h1 : (1 : Fin 2) ∈ s
    · right; right; left
      ext i
      fin_cases i <;> simp [h0, h1]
    · left
      ext i
      fin_cases i <;> simp [h0, h1]



/-- Cost of releasing a mask is the loss of retained bundle value. -/


theorem mask_subadditive :
    maskCost ∅ = 0 ∧
    (∀ s t, maskCost (s ∪ t) ≤ maskCost s + maskCost t) ∧
    maskCost Finset.univ < maskCost {0} + maskCost {1} := by
  refine ⟨by norm_num [maskCost, bundleCost, min_def], ?_,
    by norm_num [maskCost, bundleCost, min_def]⟩
  intro s t
  rcases four_masks s with rfl | rfl | rfl | rfl <;>
    rcases four_masks t with rfl | rfl | rfl | rfl <;>
    norm_num [maskCost, bundleCost, min_def]



theorem bundle_failure :
    ¬ ∃ P, PBE subadditiveBundleGame P (fun _ => Finset.univ) := by
  rintro ⟨P, hp⟩
  let t : Fin 2 × Fin 2 := (0, 0)
  obtain ⟨u, z, _, _, hl, _⟩ := hp.supported t ∅
  have hn : 0 ≤ Total subadditiveBundleGame.val u := by
    unfold Total
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ if i = 0 then (u.1.val : ℝ) else (u.2.val : ℝ)
    split <;> positivity
  have ho := hp.optimal t ∅
  unfold net at ho
  rw [full_price hp t] at ho
  have ht : Total subadditiveBundleGame.val t = 0 := by
    norm_num [Total, subadditiveBundleGame, t, Fin.sum_univ_two]
  rw [ht] at ho
  change P t ∅ - maskCost ∅ ≤ 0 - maskCost Finset.univ at ho
  norm_num [maskCost, bundleCost, min_def] at ho
  linarith

namespace ThreeAtom







lemma mix_price {v s P : ℚ} (h : BestReply v s P)
    (a : 0 < s) (b : s < 1) : P = v-1 :=
  le_antisymm (h.disclose b) (h.silent a)

lemma silent_of_lt {v s P : ℚ} (h : BestReply v s P)
    (a : v-1 < P) : s = 1 :=
  le_antisymm h.le_one (not_lt.mp fun b => a.not_ge (h.disclose b))

lemma disclose_of_lt {v s P : ℚ} (h : BestReply v s P)
    (a : P < v-1) : s = 0 :=
  le_antisymm (not_lt.mp fun b => a.not_ge (h.silent b)) h.nonneg

lemma fraction {a b : ℚ} (ha : 0 < a) (hab : a < b) :
    ∃ s : ℚ, 0 < s ∧ s < 1 ∧ b*s = a := by
  have hb := ha.trans hab
  refine ⟨a/b, div_pos ha hb, (div_lt_one hb).mpr hab, ?_⟩
  field_simp

theorem mixedPBE_iff (π : Fin 3 → ℚ)
    (h0 : 0 < π 0) (h1 : 0 < π 1) (h2 : 0 < π 2) :
    MixedPBE π ↔ 2*π 0 < π 1 ∨ 5*π 0+2*π 1 < π 2 := by
  constructor
  · rintro ⟨x, y, z, P, h, hm⟩
    have hb := h.bayes
    rcases hm with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · have e : P = 0 := by linarith [mix_price h.br₀ a b]
      rw [e] at hb
      have m0 := mul_pos h0 a
      have m1 := mul_nonneg h1.le h.br₁.nonneg
      have m2 := mul_nonneg h2.le h.br₂.nonneg
      exfalso
      linarith
    · left
      have e : P = 3 := by linarith [mix_price h.br₁ a b]
      have ex := silent_of_lt h.br₀ (by linarith)
      have ez := disclose_of_lt h.br₂ (by linarith)
      rw [e, ex, ez] at hb
      linarith [mul_pos h1 (sub_pos.mpr b)]
    · right
      have e : P = 6 := by linarith [mix_price h.br₂ a b]
      have ex := silent_of_lt h.br₀ (by linarith)
      have ey := silent_of_lt h.br₁ (by linarith)
      rw [e, ex, ey] at hb
      linarith [mul_pos h2 (sub_pos.mpr b)]
  · rintro (hc | hc)
    · obtain ⟨s, a, b, e⟩ := fraction
        (by linarith : (0 : ℚ) < 2*π 0) hc
      refine ⟨1,s,0,3,⟨?_,?_,?_,?_⟩,Or.inr (Or.inl ⟨a,b⟩)⟩
      · exact ⟨by norm_num, le_rfl, fun _ => by norm_num,
          fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨a.le,b.le,fun _ => by norm_num,fun _ => by norm_num⟩
      · exact ⟨le_rfl,by norm_num,fun h => absurd h (lt_irrefl _),
          fun _ => by norm_num⟩
      · linarith
    · obtain ⟨s, a, b, e⟩ := fraction
        (by linarith : (0 : ℚ) < 5*π 0+2*π 1) hc
      refine ⟨1,1,s,6,⟨?_,?_,?_,?_⟩,Or.inr (Or.inr ⟨a,b⟩)⟩
      · exact ⟨by norm_num,le_rfl,fun _ => by norm_num,
          fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨by norm_num,le_rfl,fun _ => by norm_num,
          fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨a.le,b.le,fun _ => by norm_num,fun _ => by norm_num⟩
      · linarith

theorem uniform_no_mixed : ¬ MixedPBE (fun _ => 1/3) := by
  rw [mixedPBE_iff _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end ThreeAtom

theorem costly_disclosure_pbe_unraveling_subadditive_and_three_atom_games
    [Fintype T] (G : Game k T) (p : Menu k T) (h : Floor G p) :
    (PBE G p (fun _ => Finset.univ) ↔ Marginal G p) ∧
    ((∃ P, PBE G P (fun _ => Finset.univ)) ↔ Marginal G p) ∧
    (maskCost ∅ = 0 ∧
      (∀ s t, maskCost (s ∪ t) ≤ maskCost s + maskCost t) ∧
      maskCost Finset.univ < maskCost {0} + maskCost {1}) ∧
    (¬ ∃ P, PBE subadditiveBundleGame P (fun _ => Finset.univ)) ∧
    (∀ π : Fin 3 → ℚ, 0 < π 0 → 0 < π 1 → 0 < π 2 →
      (ThreeAtom.MixedPBE π ↔
        2*π 0 < π 1 ∨ 5*π 0+2*π 1 < π 2)) ∧
    ¬ ThreeAtom.MixedPBE (fun _ => 1/3) :=
  ⟨(unraveling G p h).1, (unraveling G p h).2, mask_subadditive,
    bundle_failure, ThreeAtom.mixedPBE_iff, ThreeAtom.uniform_no_mixed⟩


end Sec1

namespace V3Internal

lemma quartic_integral (f : ℝ → ℝ) (t a b c d e : ℝ)
    (hf : ∀ x, f x = a+b*x+c*x^2+d*x^3+e*x^4) :
    (∫ x in (0 : ℝ)..t, f x) =
      a*t+b*t^2/2+c*t^3/3+d*t^4/4+e*t^5/5 := by
  let P : ℝ → ℝ := fun x =>
    a*x+b*x^2/2+c*x^3/3+d*x^4/4+e*x^5/5
  have hd : ∀ x, HasDerivAt P (f x) x := by
    intro x
    rw [hf x]
    unfold P
    have h := hasDerivAt_id' x
    convert ((((h.const_mul a).add
      (((h.pow 2).const_mul b).div_const 2)).add
      (((h.pow 3).const_mul c).div_const 3)).add
      (((h.pow 4).const_mul d).div_const 4)).add
      (((h.pow 5).const_mul e).div_const 5) using 1 <;> ring
  have hc : Continuous f := by
    rw [show f = fun x => a+b*x+c*x^2+d*x^3+e*x^4 from funext hf]
    fun_prop
  have h : (∫ x in (0 : ℝ)..t, f x) = P t-P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [h]
  dsimp only [P]
  ring

lemma cubic_integral (f : ℝ → ℝ) (t a b c d : ℝ)
    (hf : ∀ x, f x = a+b*x+c*x^2+d*x^3) :
    (∫ x in (0 : ℝ)..t, f x) =
      a*t+b*t^2/2+c*t^3/3+d*t^4/4 := by
  have h := quartic_integral f t a b c d 0
    (by intro x; rw [hf]; ring)
  simpa using h

structure IID where
  B : ℝ
  p : ℝ
  c : ℝ
  F : ℝ → ℝ
  f : ℝ → ℝ
  p_pos : 0 < p
  c_pos : 0 < c
  threshold_lt : p+c < B
  cdf_zero : F 0 = 0
  cdf_top : F B = 1
  cdf_pos : 0 < F (p+c)
  density_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) B, 0 ≤ f x
  density_cont : Continuous f
  derivative : ∀ x ∈ Set.Icc (0 : ℝ) B, HasDerivAt F (f x) x
  centered : (∫ x in (0 : ℝ)..(p+c), (x-p)*f x) = 0

def τ (L : IID) := L.p+L.c

lemma tau_pos (L : IID) : 0 < τ L := add_pos L.p_pos L.c_pos

def gamma (L : IID) (n : ℕ) :=
  (n : ℝ)*L.c*L.f (τ L)/L.F (τ L)

def uniform (B p : ℝ) (hp : 0 < p) (hB : p+p < B) : IID where
  B := B
  p := p
  c := p
  F := fun x => x/B
  f := fun _ => 1/B
  p_pos := hp
  c_pos := hp
  threshold_lt := hB
  cdf_zero := zero_div _
  cdf_top := div_self (by linarith)
  cdf_pos := div_pos (by linarith) (by linarith)
  density_nonneg := fun _ _ => div_nonneg (by norm_num) (by linarith)
  density_cont := continuous_const
  derivative := fun x _ => (hasDerivAt_id' x).div_const B
  centered := by
    have h := cubic_integral (fun x => (x-p)*(1/B))
      (p+p) (-p/B) (1/B) 0 0 (by intro x; ring)
    rw [h]
    ring

def U : IID := uniform 10 2 (by norm_num) (by norm_num)

def linearLaw : IID where
  B := 10
  p := 8/3
  c := 4/3
  F := fun x => x^2/100
  f := fun x => x/50
  p_pos := by norm_num
  c_pos := by norm_num
  threshold_lt := by norm_num
  cdf_zero := by norm_num
  cdf_top := by norm_num
  cdf_pos := by norm_num
  density_nonneg := fun _ h => div_nonneg h.1 (by norm_num)
  density_cont := by fun_prop
  derivative := by
    intro x _
    convert ((hasDerivAt_id' x).pow 2).div_const 100 using 1 <;> ring
  centered := by
    have h := cubic_integral
      (fun x => (x-8/3)*(x/50)) (8/3+4/3)
      0 (-8/150) (1/50) 0 (by intro x; ring)
    rw [h]
    norm_num

def rho (L : IID) (z : ℝ) :=
  τ L*L.f (τ L*z)/L.F (τ L)

lemma silence_section (L : IID) {z g t : ℝ}
    (hg : 0 ≤ g) (ht : t ≤ L.B/τ L-1) :
    (z ∈ Set.Icc (0 : ℝ) (L.B/τ L) ∧ max (z-1) 0+g ≤ t) ↔
    (z ∈ Set.Icc (0 : ℝ) 1 ∧ g ≤ t) ∨
    ∃ u ∈ Set.Icc (0 : ℝ) t, z = 1+t-u ∧ g ≤ u := by
  have hτ : 1 < L.B/τ L := by
    apply (lt_div_iff₀ (tau_pos L)).mpr
    rw [one_mul]
    exact L.threshold_lt
  constructor
  · rintro ⟨⟨hz,_⟩,h⟩
    by_cases h1 : z ≤ 1
    · rw [max_eq_right (by linarith : z-1 ≤ 0)] at h
      exact Or.inl ⟨⟨hz,h1⟩, by linarith⟩
    · rw [max_eq_left (by linarith : 0 ≤ z-1)] at h
      exact Or.inr ⟨1+t-z,⟨by linarith,by linarith⟩,by ring,by linarith⟩
  · rintro (⟨⟨hz,h1⟩,h⟩ | ⟨u,⟨hu,hut⟩,he,hgu⟩)
    · refine ⟨⟨hz,by linarith⟩,?_⟩
      rw [max_eq_right (by linarith : z-1 ≤ 0)]
      linarith
    · refine ⟨⟨by linarith,by linarith⟩,?_⟩
      rw [max_eq_left (by linarith : 0 ≤ z-1)]
      linarith

lemma upper_surplus (L : IID) (t u s : ℝ) :
    (1+t-u-L.p/τ L)+s-t = L.c/τ L+(s-u) := by
  have h : L.p/τ L + L.c/τ L = 1 := by
    rw [← add_div]
    exact div_self (tau_pos L).ne'
  linarith

def silenceIntegral (L : IID) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0,t,a,b => a*1-b*t
  | n+1,t,a,b =>
      (∫ z in (0 : ℝ)..1,
        silenceIntegral L n t (a+b*(z-L.p/τ L)) b * rho L z) +
      (∫ u in (0 : ℝ)..t,
        silenceIntegral L n u (a+b*(L.c/τ L)) b * rho L (1+t-u))

def mass (L : IID) (n : ℕ) (δ : ℝ) :=
  silenceIntegral L n (δ/τ L) 1 0

def numerator (L : IID) (n : ℕ) (δ : ℝ) :=
  τ L * silenceIntegral L n (δ/τ L) (δ/τ L) 1

def phi (L : IID) (n : ℕ) (δ : ℝ) :=
  numerator L n δ / mass L n δ

def Moments (L : IID) (n : ℕ) (M D : ℝ → ℝ) : Prop :=
  ∀ t a b, silenceIntegral L n t a b = a*M t-b*D t

lemma moments_zero (L : IID) :
    Moments L 0 (fun _ => 1) (fun t => t) := by
  intro t a b
  rfl

lemma moment_formula {L : IID} {n : ℕ} {M D : ℝ → ℝ}
    (h : Moments L n M D) (t : ℝ) :
    mass L n (τ L*t) = M t ∧
    numerator L n (τ L*t) = τ L*(t*M t-D t) ∧
    phi L n (τ L*t) = τ L*(t*M t-D t)/M t := by
  have e : τ L*t/τ L = t := by
    apply (div_eq_iff (tau_pos L).ne').mpr
    ring
  unfold Moments at h
  have hm : mass L n (τ L*t) = M t := by
    unfold mass
    rw [e,h]
    ring
  have hn : numerator L n (τ L*t) = τ L*(t*M t-D t) := by
    unfold numerator
    rw [e,h]
    ring
  exact ⟨hm,hn,by unfold phi; rw [hm,hn]⟩

def Flat (L : IID) : Prop :=
  L.p/τ L = 1/2 ∧ L.c/τ L = 1/2 ∧ ∀ z, rho L z = 1

lemma flat_uniform (B p : ℝ) (hp : 0 < p) (hB : p+p < B) :
    Flat (uniform B p hp hB) := by
  have e : p/(p+p) = 1/2 := by
    apply (div_eq_iff (by linarith : p+p ≠ 0)).mpr
    ring
  refine ⟨e,e,?_⟩
  intro z
  change (p+p)*(1/B)/((p+p)/B) = 1
  rw [show (p+p)*(1/B) = (p+p)/B by ring]
  exact div_self (div_pos (by linarith) (by linarith)).ne'

lemma flatU : Flat U := flat_uniform _ _ _ _

lemma uniform_step {L : IID} (hL : Flat L)
    {n : ℕ} {M D : ℝ → ℝ} (ih : Moments L n M D)
    (t a b : ℝ) :
    silenceIntegral L (n+1) t a b =
      a*M t-b*D t +
      (∫ u in (0 : ℝ)..t, (a+b*(1/2))*M u-b*D u) := by
  unfold Moments at ih
  rw [silenceIntegral]
  simp only [ih,hL.1,hL.2.1,hL.2.2,mul_one]
  have lo := cubic_integral
    (fun z => (a+b*(z-1/2))*M t-b*D t)
    1 ((a-b/2)*M t-b*D t) (b*M t) 0 0 (by intro z; ring)
  rw [lo]
  ring

def MU2 (t : ℝ) := 1+2*t+t^2/2
def DU2 (t : ℝ) := t^2/2+t^3/6
def NU2 (t : ℝ) := t*MU2 t-DU2 t
def MU3 (t : ℝ) := 1+3*t+3*t^2/2+t^3/6
def PU3 (t : ℝ) := t^3+6*t^2-12
def DU3 (t : ℝ) := t*PU3 t/24
def NU3 (t : ℝ) := t*MU3 t-DU3 t
def ML2 (t : ℝ) := 1+4*t+4*t^2+4*t^3/3+t^4/6
def PL2 (t : ℝ) := 3*t^4+20*t^3+40*t^2-30
def DL2 (t : ℝ) := t*PL2 t/90
def NL2 (t : ℝ) := t*ML2 t-DL2 t

lemma uniform_one {L : IID} (h : Flat L) :
    Moments L 1 (fun t => 1+t) (fun t => (t+t^2)/2) := by
  intro t a b
  rw [uniform_step h (moments_zero L) t a b]
  have hi := cubic_integral (fun u => (a+b*(1/2))*1-b*u)
    t (a+b/2) (-b) 0 0 (by intro u; ring)
  rw [hi]
  ring

lemma uniform_two {L : IID} (h : Flat L) :
    Moments L 2 MU2 DU2 := by
  intro t a b
  rw [uniform_step h (uniform_one h) t a b]
  have hi := cubic_integral
    (fun u => (a+b*(1/2))*(1+u)-b*((u+u^2)/2))
    t (a+b/2) a (-b/2) 0 (by intro u; ring)
  rw [hi]
  unfold MU2 DU2
  ring

lemma uniform_three {L : IID} (h : Flat L) :
    Moments L 3 MU3 DU3 := by
  intro t a b
  rw [uniform_step h (uniform_two h) t a b]
  have hi := cubic_integral
    (fun u => (a+b*(1/2))*MU2 u-b*DU2 u)
    t (a+b/2) (2*a+b) (a/2-b/4) (-b/6)
    (by intro u; unfold MU2 DU2; ring)
  rw [hi]
  unfold MU2 DU2 MU3 DU3 PU3
  ring

lemma linear_parameters :
    linearLaw.p / τ linearLaw = 2/3 ∧
    linearLaw.c / τ linearLaw = 1/3 ∧
    ∀ z, rho linearLaw z = 2*z := by
  refine ⟨by norm_num [τ, linearLaw],
    by norm_num [τ, linearLaw], ?_⟩
  intro z
  unfold rho τ
  dsimp only [linearLaw]
  ring

lemma linear_step {n : ℕ} {M D : ℝ → ℝ}
    (ih : Moments linearLaw n M D) (t a b : ℝ) :
    silenceIntegral linearLaw (n+1) t a b =
      a*M t-b*D t +
      (∫ u in (0 : ℝ)..t,
        ((a+b*(1/3))*M u-b*D u)*(2*(1+t-u))) := by
  unfold Moments at ih
  rw [silenceIntegral]
  simp only [ih, linear_parameters.1, linear_parameters.2.1,
    linear_parameters.2.2]
  have lo := cubic_integral
    (fun z => ((a+b*(z-2/3))*M t-b*D t)*(2*z))
    1 0 (2*((a-2*b/3)*M t-b*D t)) (2*b*M t) 0
    (by intro z; ring)
  rw [lo]
  ring

def ML1 (t : ℝ) : ℝ := 1+2*t+t^2

def DL1 (t : ℝ) : ℝ := t/3+2*t^2/3+t^3/3

lemma linear_one : Moments linearLaw 1 ML1 DL1 := by
  intro t a b
  rw [linear_step (moments_zero linearLaw) t a b]
  have hi := cubic_integral
    (fun u => ((a+b*(1/3))*1-b*u)*(2*(1+t-u)))
    t (2*(a+b/3)*(1+t))
    (-2*(a+b/3)-2*b*(1+t)) (2*b) 0
    (by intro u; ring)
  rw [hi]
  unfold ML1 DL1
  ring

lemma linear_two : Moments linearLaw 2 ML2 DL2 := by
  intro t a b
  rw [linear_step linear_one t a b]
  have hi := quartic_integral
    (fun u => ((a+b*(1/3))*ML1 u-b*DL1 u)*(2*(1+t-u)))
    t
    (2*(a+b/3)*(1+t))
    (2*((2*a+b/3)*(1+t)-(a+b/3)))
    (2*((a-b/3)*(1+t)-(2*a+b/3)))
    (2*((-b/3)*(1+t)-(a-b/3)))
    (2*b/3)
    (by intro u; unfold ML1 DL1; ring)
  rw [hi]
  unfold ML1 DL1 ML2 DL2 PL2
  ring

theorem linear_two_formula (t : ℝ) :
    mass linearLaw 2 (τ linearLaw*t) = ML2 t ∧
    numerator linearLaw 2 (τ linearLaw*t) =
      τ linearLaw*NL2 t ∧
    phi linearLaw 2 (τ linearLaw*t) =
      τ linearLaw*NL2 t/ML2 t :=
  moment_formula linear_two t

theorem uniform_two_formula {L : IID} (h : Flat L) (t : ℝ) :
    mass L 2 (τ L*t) = MU2 t ∧
    numerator L 2 (τ L*t) = τ L*NU2 t ∧
    phi L 2 (τ L*t) = τ L*NU2 t/MU2 t :=
  moment_formula (uniform_two h) t

theorem uniform_three_formula {L : IID} (h : Flat L) (t : ℝ) :
    mass L 3 (τ L*t) = MU3 t ∧
    numerator L 3 (τ L*t) = τ L*NU3 t ∧
    phi L 3 (τ L*t) = τ L*NU3 t/MU3 t :=
  moment_formula (uniform_three h) t

lemma fixed_point_iff_deficit_zero
    {L : IID} {n : ℕ} {M D : ℝ → ℝ}
    (h : Moments L n M D) (t : ℝ) (hm : 0 < M t) :
    phi L n (τ L*t) = τ L*t ↔ D t = 0 := by
  rw [(moment_formula h t).2.2, div_eq_iff hm.ne']
  constructor
  · intro he
    have hz : τ L * D t = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left (tau_pos L).ne'
  · intro hd
    rw [hd]
    ring

theorem linear_positive_fixed_point (t : ℝ) (ht : 0 < t) :
    phi linearLaw 2 (τ linearLaw*t) = τ linearLaw*t ↔
      PL2 t = 0 := by
  have hm : 0 < ML2 t := by
    unfold ML2
    positivity
  rw [fixed_point_iff_deficit_zero linear_two t hm]
  unfold DL2
  constructor
  · intro he
    have hz : t * PL2 t = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left ht.ne'
  · intro he
    rw [he]
    ring

theorem uniform_three_positive_fixed_point
    {L : IID} (h : Flat L) (t : ℝ) (ht : 0 < t) :
    phi L 3 (τ L*t) = τ L*t ↔ PU3 t = 0 := by
  have hm : 0 < MU3 t := by
    unfold MU3
    positivity
  rw [fixed_point_iff_deficit_zero (uniform_three h) t hm]
  unfold DU3
  constructor
  · intro he
    have hz : t * PU3 t = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left ht.ne'
  · intro he
    rw [he]
    ring

/-! II. Continued: phase transition and concrete fixed-point laws. -/

def Unravels (L : IID) (n : ℕ) : Prop :=
  ∀ δ ∈ Set.Ioc (0 : ℝ) (L.B - τ L), phi L n δ < δ

def PositiveFixedPoint (L : IID) (n : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Set.Ioo (0 : ℝ) (L.B - τ L) ∧ phi L n δ = δ

lemma threshold_gap_pos (L : IID) : 0 < L.B - τ L :=
  sub_pos.mpr L.threshold_lt

lemma scaled_argument (L : IID) (δ : ℝ) :
    τ L * (δ / τ L) = δ := by
  field_simp [(tau_pos L).ne']

lemma phi_of_moments {L : IID} {n : ℕ} {M D : ℝ → ℝ}
    (h : Moments L n M D) (δ : ℝ) :
    phi L n δ =
      τ L * ((δ / τ L) * M (δ / τ L) - D (δ / τ L)) /
        M (δ / τ L) := by
  have e := (moment_formula h (δ / τ L)).2.2
  rw [scaled_argument] at e
  exact e

lemma phi_factor_formula {L : IID} {n : ℕ} {M Q : ℝ → ℝ}
    (h : Moments L n M (fun t => t * Q t)) :
    phi L n = fun δ =>
      δ * (M (δ / τ L) - Q (δ / τ L)) / M (δ / τ L) := by
  funext δ
  rw [phi_of_moments h]
  have ht := (tau_pos L).ne'
  congr 1
  field_simp
  <;> ring

lemma phi_derivative_of_factor {L : IID} {n : ℕ} {M Q : ℝ → ℝ}
    (h : Moments L n M (fun t => t * Q t))
    (hm : M 0 = 1)
    (hM : DifferentiableAt ℝ M 0)
    (hQ : DifferentiableAt ℝ Q 0) :
    HasDerivAt (phi L n) (1 - Q 0) 0 := by
  rw [phi_factor_formula h, hasDerivAt_iff_tendsto_slope_zero]
  have hd : ContinuousAt (fun t : ℝ => t / τ L) 0 := continuousAt_id.div_const _
  have hm0 : ContinuousAt M (0 / τ L) := by simpa using hM.continuousAt
  have hq0 : ContinuousAt Q (0 / τ L) := by simpa using hQ.continuousAt
  have hm' : ContinuousAt (fun t : ℝ => M (t / τ L)) 0 := ContinuousAt.comp hm0 hd
  have hq' : ContinuousAt (fun t : ℝ => Q (t / τ L)) 0 := ContinuousAt.comp hq0 hd
  have hc : ContinuousAt (fun t : ℝ => (M (t / τ L) - Q (t / τ L)) / M (t / τ L)) 0 :=
    (hm'.sub hq').div hm' (by simp [hm])
  have hlim : Tendsto (fun t : ℝ => (M (t / τ L) - Q (t / τ L)) / M (t / τ L)) (𝓝[≠] 0) (𝓝 (1 - Q 0)) := by
    simpa [hm] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [zero_add, zero_mul, zero_div, sub_zero, smul_eq_mul]
  field_simp [ht]

lemma phi_zero_of_factor {L : IID} {n : ℕ} {M Q : ℝ → ℝ}
    (h : Moments L n M (fun t => t * Q t)) :
    phi L n 0 = 0 := by
  rw [phi_factor_formula h]
  simp

lemma phi_lt_of_positive_deficit
    {L : IID} {n : ℕ} {M D : ℝ → ℝ}
    (h : Moments L n M D) (t : ℝ)
    (hm : 0 < M t) (hd : 0 < D t) :
    phi L n (τ L*t) < τ L*t := by
  rw [(moment_formula h t).2.2, div_lt_iff₀ hm]
  nlinarith [mul_pos (tau_pos L) hd]

lemma phi_gt_of_negative_deficit
    {L : IID} {n : ℕ} {M D : ℝ → ℝ}
    (h : Moments L n M D) (t : ℝ)
    (hm : 0 < M t) (hd : D t < 0) :
    τ L*t < phi L n (τ L*t) := by
  rw [(moment_formula h t).2.2, lt_div_iff₀ hm]
  nlinarith [mul_neg_of_pos_of_neg (tau_pos L) hd]

/-- A strictly super-unit derivative gives a positive interior
    displacement on every sufficiently short right interval. -/
lemma supercritical_displacement {f : ℝ → ℝ} {g B : ℝ}
    (hB : 0 < B) (hf : f 0 = 0)
    (hd : HasDerivAt f g 0) (hg : 1 < g) :
    ∃ x ∈ Set.Ioo (0 : ℝ) B, x < f x := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have he : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 1 < slope f 0 x :=
    hs.eventually (lt_mem_nhds hg)
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := by
    intro x hx
    exact (show x ≠ 0 from (show 0 < x from hx).ne')
  have he' : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 < slope f 0 x :=
    he.filter_mono (nhdsWithin_mono _ hsub)
  have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < B :=
    (gt_mem_nhds hB).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
    self_mem_nhdsWithin
  obtain ⟨x, hx, hxb, hxs⟩ := (hp.and (hb.and he')).exists
  refine ⟨x, ⟨hx, hxb⟩, ?_⟩
  rw [slope_def_field, hf, sub_zero, sub_zero] at hxs
  exact (one_lt_div hx).mp hxs

theorem supercritical_fixed_point
    {f : ℝ → ℝ} {g B : ℝ}
    (hB : 0 < B)
    (hc : ContinuousOn f (Set.Icc 0 B))
    (hf : f 0 = 0)
    (hd : HasDerivAt f g 0)
    (hg : 1 < g)
    (hend : f B < B) :
    ∃ x ∈ Set.Ioo (0 : ℝ) B, f x = x := by
  obtain ⟨a, ⟨ha, hab⟩, hfa⟩ :=
    supercritical_displacement hB hf hd hg
  have hsub : Set.Icc a B ⊆ Set.Icc (0 : ℝ) B :=
    fun _ hx => ⟨ha.le.trans hx.1, hx.2⟩
  have hcont : ContinuousOn (fun x => f x - x) (Set.Icc a B) :=
    (hc.mono hsub).sub continuousOn_id
  have hz : (0 : ℝ) ∈ Set.Icc (f B - B) (f a - a) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, he⟩ :=
    intermediate_value_Icc' hab.le hcont hz
  change f x - x = 0 at he
  have hxb : x < B := by
    rcases hx.2.eq_or_lt with e | h
    · subst x
      linarith
    · exact h
  exact ⟨x, ⟨ha.trans_le hx.1, hxb⟩, sub_eq_zero.mp he⟩

theorem iid_supercritical_fixed_point (L : IID) (n : ℕ)
    (hc : ContinuousOn (phi L n) (Set.Icc 0 (L.B - τ L)))
    (hz : phi L n 0 = 0)
    (hd : HasDerivAt (phi L n) (gamma L n) 0)
    (hg : 1 < gamma L n)
    (hend : phi L n (L.B - τ L) < L.B - τ L) :
    ∃ δ, PositiveFixedPoint L n δ :=
  supercritical_fixed_point (threshold_gap_pos L) hc hz hd hg hend

/-- Replacing the strict terminal inequality by a weak one
    permits the only positive fixed point to be the endpoint. -/
theorem weak_endpoint_counterexample :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      f 0 = 0 ∧
      HasDerivAt f 2 0 ∧
      f 1 ≤ 1 ∧
      f 1 = 1 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, x < f x) ∧
      ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, f x = x := by
  let f : ℝ → ℝ := fun x => 2*x-x^2
  have hgt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x < f x := by
    intro x hx
    dsimp [f]
    nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  refine ⟨f, by unfold f; fun_prop, by norm_num [f], ?_,
    by norm_num [f], by norm_num [f], hgt, ?_⟩
  · have h := hasDerivAt_id' (0 : ℝ)
    convert (h.const_mul 2).sub (h.pow 2) using 1 <;>
      norm_num [f]
  · rintro ⟨x, hx, he⟩
    exact (hgt x hx).ne he.symm

/-! Critical uniform law. -/

def QU2 (t : ℝ) := t/2+t^2/6
def QU3 (t : ℝ) := PU3 t/24
def QL2 (t : ℝ) := PL2 t/90

lemma uniform_two_factor {L : IID} (h : Flat L) :
    Moments L 2 MU2 (fun t => t * QU2 t) := by
  intro t a b
  rw [uniform_two h t a b]
  unfold DU2 QU2
  ring

lemma uniform_three_factor {L : IID} (h : Flat L) :
    Moments L 3 MU3 (fun t => t * QU3 t) := by
  intro t a b
  rw [uniform_three h t a b]
  unfold DU3 QU3
  ring

lemma linear_two_factor :
    Moments linearLaw 2 ML2 (fun t => t * QL2 t) := by
  intro t a b
  rw [linear_two t a b]
  unfold DL2 QL2
  ring

lemma flat_gamma (L : IID) (h : Flat L) (n : ℕ) :
    gamma L n = (n : ℝ)/2 := by
  have hr := h.2.2 1
  unfold rho at hr
  rw [mul_one] at hr
  have hf : L.F (τ L) ≠ 0 := L.cdf_pos.ne'
  have he := (div_eq_iff hf).mp hr
  have hc := (div_eq_iff (tau_pos L).ne').mp h.2.1
  unfold gamma
  apply (div_eq_iff hf).mpr
  rw [hc]
  nlinarith [congrArg (fun x : ℝ => (n : ℝ)/2*x) he]

lemma gamma_U2 : gamma U 2 = 1 := by
  rw [flat_gamma U flatU]
  norm_num

lemma gamma_U3 : gamma U 3 = 3/2 := by
  rw [flat_gamma U flatU]
  norm_num

lemma gamma_linear_two : gamma linearLaw 2 = 4/3 := by
  norm_num [gamma, τ, linearLaw]

theorem uniform_two_derivative {L : IID} (h : Flat L) :
    HasDerivAt (phi L 2) (gamma L 2) 0 := by
  have hd := phi_derivative_of_factor (uniform_two_factor h)
    (by norm_num [MU2])
    (by unfold MU2; fun_prop)
    (by unfold QU2; fun_prop)
  rw [flat_gamma L h]
  simpa [QU2] using hd

theorem uniform_three_derivative {L : IID} (h : Flat L) :
    HasDerivAt (phi L 3) (gamma L 3) 0 := by
  have hd := phi_derivative_of_factor (uniform_three_factor h)
    (by norm_num [MU3])
    (by unfold MU3; fun_prop)
    (by unfold QU3 PU3; fun_prop)
  rw [flat_gamma L h]
  convert hd using 1
  norm_num [QU3, PU3]

theorem linear_two_derivative :
    HasDerivAt (phi linearLaw 2) (gamma linearLaw 2) 0 := by
  have hd := phi_derivative_of_factor linear_two_factor
    (by norm_num [ML2])
    (by unfold ML2; fun_prop)
    (by unfold QL2 PL2; fun_prop)
  rw [gamma_linear_two]
  convert hd using 1
  norm_num [QL2, PL2]

theorem uniform_two_strict {L : IID} (h : Flat L)
    (δ : ℝ) (hδ : 0 < δ) :
    phi L 2 δ < δ := by
  let t := δ / τ L
  have ht : 0 < t := div_pos hδ (tau_pos L)
  have hm : 0 < MU2 t := by
    unfold MU2
    positivity
  have hd : 0 < DU2 t := by
    unfold DU2
    positivity
  have he := phi_lt_of_positive_deficit (uniform_two h) t hm hd
  dsimp only [t] at he
  rw [scaled_argument] at he
  exact he

theorem uniform_two_unravels {L : IID} (h : Flat L) :
    Unravels L 2 :=
  fun δ hδ => uniform_two_strict h δ hδ.1

theorem uniform_two_no_positive_fixed_point {L : IID} (h : Flat L) :
    ¬ ∃ δ, PositiveFixedPoint L 2 δ := by
  rintro ⟨δ, hδ, he⟩
  exact (uniform_two_strict h δ hδ.1).ne he

/-! Strict monotonicity and exact rational root isolation. -/

lemma PU3_strict : StrictMonoOn PU3 (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h2 : x^2 < y^2 := by
    nlinarith [mul_pos (sub_pos.mpr hxy)
      (show 0 < y+x by linarith)]
  have h3 : x^3 ≤ y^3 := by
    gcongr
  unfold PU3
  linarith

lemma PL2_strict : StrictMonoOn PL2 (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h2 : x^2 < y^2 := by
    nlinarith [mul_pos (sub_pos.mpr hxy)
      (show 0 < y+x by linarith)]
  have h3 : x^3 ≤ y^3 := by
    gcongr
  have h4 : x^4 ≤ y^4 := by
    gcongr
  unfold PL2
  linarith

lemma isolated_positive_root {P : ℝ → ℝ} {a b : ℝ}
    (hc : Continuous P)
    (hs : StrictMonoOn P (Set.Ici (0 : ℝ)))
    (ha : 0 < a) (hab : a < b)
    (hpa : P a < 0) (hpb : 0 < P b) :
    ∃ r ∈ Set.Ioo a b, P r = 0 ∧
      ∀ t : ℝ, 0 < t → (P t = 0 ↔ t = r) := by
  obtain ⟨r, hr, he⟩ :=
    intermediate_value_Icc hab.le hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (P a) (P b) from
        ⟨hpa.le, hpb.le⟩)
  have har : a < r := by
    rcases hr.1.eq_or_lt with e | h
    · subst r
      linarith
    · exact h
  have hrb : r < b := by
    rcases hr.2.eq_or_lt with e | h
    · subst r
      linarith
    · exact h
  refine ⟨r, ⟨har,hrb⟩, he, ?_⟩
  intro t ht
  constructor
  · intro hp
    exact hs.injOn ht.le (ha.trans har).le (hp.trans he.symm)
  · rintro rfl
    exact he

theorem PU3_root :
    ∃ r ∈ Set.Ioo (1283/1000 : ℝ) (1284/1000),
      PU3 r = 0 ∧
      ∀ t : ℝ, 0 < t → (PU3 t = 0 ↔ t = r) := by
  apply isolated_positive_root
    (by unfold PU3; fun_prop) PU3_strict
  all_goals norm_num [PU3]

theorem PL2_root :
    ∃ r ∈ Set.Ioo (730/1000 : ℝ) (731/1000),
      PL2 r = 0 ∧
      ∀ t : ℝ, 0 < t → (PL2 t = 0 ↔ t = r) := by
  apply isolated_positive_root
    (by unfold PL2; fun_prop) PL2_strict
  all_goals norm_num [PL2]

lemma scaled_fixed_point_classification
    {L : IID} {n : ℕ} {P : ℝ → ℝ} {r : ℝ}
    (hfixed : ∀ t : ℝ, 0 < t →
      (phi L n (τ L*t) = τ L*t ↔ P t = 0))
    (hroot : ∀ t : ℝ, 0 < t → (P t = 0 ↔ t = r))
    (δ : ℝ) (hδ : 0 < δ) :
    phi L n δ = δ ↔ δ = τ L*r := by
  have ht := div_pos hδ (tau_pos L)
  have he := (hfixed _ ht).trans (hroot _ ht)
  rw [scaled_argument] at he
  rw [he, div_eq_iff (tau_pos L).ne']
  rw [mul_comm r]

theorem uniform_three_root :
    ∃ r ∈ Set.Ioo (1283/1000 : ℝ) (1284/1000),
      PU3 r = 0 ∧
      PositiveFixedPoint U 3 (τ U*r) ∧
      (∀ δ : ℝ, 0 < δ →
        (phi U 3 δ = δ ↔ δ = τ U*r)) := by
  obtain ⟨r, hr, he, hu⟩ := PU3_root
  have hp : 0 < r := by linarith [hr.1]
  have hf := scaled_fixed_point_classification
    (uniform_three_positive_fixed_point flatU) hu
  refine ⟨r, hr, he, ⟨?_, ?_⟩, hf⟩
  · change 0 < τ U*r ∧ τ U*r < U.B - τ U
    norm_num [τ, U, uniform]
    constructor <;> linarith [hr.1,hr.2]
  · exact (uniform_three_positive_fixed_point flatU r hp).mpr he

theorem linear_two_root :
    ∃ r ∈ Set.Ioo (730/1000 : ℝ) (731/1000),
      PL2 r = 0 ∧
      PositiveFixedPoint linearLaw 2 (τ linearLaw*r) ∧
      (∀ δ : ℝ, 0 < δ →
        (phi linearLaw 2 δ = δ ↔ δ = τ linearLaw*r)) := by
  obtain ⟨r, hr, he, hu⟩ := PL2_root
  have hp : 0 < r := by linarith [hr.1]
  have hf := scaled_fixed_point_classification
    linear_positive_fixed_point hu
  refine ⟨r, hr, he, ⟨?_, ?_⟩, hf⟩
  · change 0 < τ linearLaw*r ∧
      τ linearLaw*r < linearLaw.B - τ linearLaw
    norm_num [τ, linearLaw]
    constructor <;> linarith [hr.1,hr.2]
  · exact (linear_positive_fixed_point r hp).mpr he

theorem uniform_three_unique :
    ∃! δ, PositiveFixedPoint U 3 δ := by
  obtain ⟨r, _, _, hf, hu⟩ := uniform_three_root
  refine ⟨τ U*r, hf, ?_⟩
  intro δ hδ
  exact (hu δ hδ.1.1).mp hδ.2

theorem linear_two_unique :
    ∃! δ, PositiveFixedPoint linearLaw 2 δ := by
  obtain ⟨r, _, _, hf, hu⟩ := linear_two_root
  refine ⟨τ linearLaw*r, hf, ?_⟩
  intro δ hδ
  exact (hu δ hδ.1.1).mp hδ.2

theorem uniform_three_endpoint :
    phi U 3 (U.B - τ U) < U.B - τ U := by
  have hm : 0 < MU3 (3/2) := by norm_num [MU3]
  have hd : 0 < DU3 (3/2) := by norm_num [DU3, PU3]
  have he := phi_lt_of_positive_deficit
    (uniform_three flatU) (3/2) hm hd
  have e : τ U * (3/2) = U.B - τ U := by
    norm_num [τ, U, uniform]
  rw [e] at he
  exact he

theorem linear_two_endpoint :
    phi linearLaw 2 (linearLaw.B - τ linearLaw) <
      linearLaw.B - τ linearLaw := by
  have hm : 0 < ML2 (3/2) := by norm_num [ML2]
  have hd : 0 < DL2 (3/2) := by norm_num [DL2, PL2]
  have he := phi_lt_of_positive_deficit linear_two (3/2) hm hd
  have e : τ linearLaw * (3/2) =
      linearLaw.B - τ linearLaw := by
    norm_num [τ, linearLaw]
  rw [e] at he
  exact he

theorem uniform_three_not_unravels : ¬ Unravels U 3 := by
  intro h
  obtain ⟨δ, hδ, _⟩ := uniform_three_unique
  exact (h δ ⟨hδ.1.1,hδ.1.2.le⟩).ne hδ.2

theorem linear_two_not_unravels : ¬ Unravels linearLaw 2 := by
  intro h
  obtain ⟨δ, hδ, _⟩ := linear_two_unique
  exact (h δ ⟨hδ.1.1,hδ.1.2.le⟩).ne hδ.2

/-- The weak terminal condition also fails within the uniform IID
    family, not merely for an abstract continuous function. -/
theorem uniform_weak_endpoint_counterexample :
    ∃ L : IID,
      Flat L ∧
      1 < gamma L 3 ∧
      phi L 3 0 = 0 ∧
      HasDerivAt (phi L 3) (gamma L 3) 0 ∧
      phi L 3 (L.B - τ L) = L.B - τ L ∧
      ¬ ∃ δ, PositiveFixedPoint L 3 δ := by
  obtain ⟨r, hr, he, hu⟩ := PU3_root
  have hp : 0 < r := by linarith [hr.1]
  have hB : (2 : ℝ)+2 < 4+4*r := by linarith
  let L := uniform (4+4*r) 2 (by norm_num) hB
  have hL : Flat L := flat_uniform _ _ _ _
  have hgap : L.B - τ L = τ L*r := by
    change 4+4*r-(2+2) = (2+2)*r
    ring
  refine ⟨L, hL, ?_,
    phi_zero_of_factor (uniform_three_factor hL),
    uniform_three_derivative hL, ?_, ?_⟩
  · rw [flat_gamma L hL]
    norm_num
  · rw [hgap]
    exact (uniform_three_positive_fixed_point hL r hp).mpr he
  · rintro ⟨δ, hδ, hf⟩
    have hc := scaled_fixed_point_classification
      (uniform_three_positive_fixed_point hL) hu δ hδ.1
    have hδr := hc.mp hf
    exact hδ.2.ne (hδr.trans hgap.symm)

/-- General supercritical IVT implication and the three concrete
    laws, with normalized rational isolating intervals. -/
theorem verrecchia_ftc_phase_transition_and_three_concrete_laws :
    (∀ (L : IID) (n : ℕ),
      ContinuousOn (phi L n) (Set.Icc 0 (L.B - τ L)) →
      phi L n 0 = 0 →
      HasDerivAt (phi L n) (gamma L n) 0 →
      1 < gamma L n →
      phi L n (L.B - τ L) < L.B - τ L →
      ∃ δ, PositiveFixedPoint L n δ) ∧
    (∃ L : IID,
      Flat L ∧
      1 < gamma L 3 ∧
      phi L 3 0 = 0 ∧
      HasDerivAt (phi L 3) (gamma L 3) 0 ∧
      phi L 3 (L.B - τ L) = L.B - τ L ∧
      ¬ ∃ δ, PositiveFixedPoint L 3 δ) ∧
    (gamma U 2 = 1 ∧
      phi U 2 0 = 0 ∧
      HasDerivAt (phi U 2) (gamma U 2) 0 ∧
      Unravels U 2 ∧
      ¬ ∃ δ, PositiveFixedPoint U 2 δ) ∧
    (gamma U 3 = 3/2 ∧
      phi U 3 0 = 0 ∧
      HasDerivAt (phi U 3) (gamma U 3) 0 ∧
      phi U 3 (U.B - τ U) < U.B - τ U ∧
      ¬ Unravels U 3 ∧
      (∃! δ, PositiveFixedPoint U 3 δ) ∧
      ∃ r ∈ Set.Ioo (1283/1000 : ℝ) (1284/1000),
        PU3 r = 0 ∧
        PositiveFixedPoint U 3 (τ U*r) ∧
        ∀ δ : ℝ, 0 < δ →
          (phi U 3 δ = δ ↔ δ = τ U*r)) ∧
    (gamma linearLaw 2 = 4/3 ∧
      phi linearLaw 2 0 = 0 ∧
      HasDerivAt (phi linearLaw 2) (gamma linearLaw 2) 0 ∧
      phi linearLaw 2 (linearLaw.B - τ linearLaw) <
        linearLaw.B - τ linearLaw ∧
      ¬ Unravels linearLaw 2 ∧
      (∃! δ, PositiveFixedPoint linearLaw 2 δ) ∧
      ∃ r ∈ Set.Ioo (730/1000 : ℝ) (731/1000),
        PL2 r = 0 ∧
        PositiveFixedPoint linearLaw 2 (τ linearLaw*r) ∧
        ∀ δ : ℝ, 0 < δ →
          (phi linearLaw 2 δ = δ ↔ δ = τ linearLaw*r)) :=
  ⟨iid_supercritical_fixed_point,
    uniform_weak_endpoint_counterexample,
    ⟨gamma_U2,
      phi_zero_of_factor (uniform_two_factor flatU),
      uniform_two_derivative flatU,
      uniform_two_unravels flatU,
      uniform_two_no_positive_fixed_point flatU⟩,
    ⟨gamma_U3,
      phi_zero_of_factor (uniform_three_factor flatU),
      uniform_three_derivative flatU,
      uniform_three_endpoint,
      uniform_three_not_unravels,
      uniform_three_unique,
      uniform_three_root⟩,
    ⟨gamma_linear_two,
      phi_zero_of_factor linear_two_factor,
      linear_two_derivative,
      linear_two_endpoint,
      linear_two_not_unravels,
      linear_two_unique,
      linear_two_root⟩⟩



def toData (L : IID) : MultiattrDisclosure.IIDData :=
  ⟨L.B, L.p, L.c, L.F, L.f⟩

lemma toData_valid (L : IID) : MultiattrDisclosure.IsValidIID (toData L) :=
  ⟨L.p_pos, L.c_pos, L.threshold_lt, L.cdf_zero, L.cdf_top, L.cdf_pos,
   L.density_nonneg, L.density_cont, L.derivative, L.centered⟩

def ofData (L : MultiattrDisclosure.IIDData) (h : MultiattrDisclosure.IsValidIID L) : IID :=
  ⟨L.B, L.p, L.c, L.F, L.f, h.p_pos, h.c_pos, h.threshold_lt, h.cdf_zero, h.cdf_top,
   h.cdf_pos, h.density_nonneg, h.density_cont, h.derivative, h.centered⟩

@[simp] lemma toData_B (L : IID) : (toData L).B = L.B := rfl
@[simp] lemma tau_toData (L : IID) : MultiattrDisclosure.τ (toData L) = τ L := rfl
@[simp] lemma gamma_toData (L : IID) (n : ℕ) : MultiattrDisclosure.gamma (toData L) n = gamma L n := rfl

lemma silenceIntegral_toData (L : IID) :
    ∀ n t a b, MultiattrDisclosure.silenceIntegral (toData L) n t a b = silenceIntegral L n t a b
  | 0, _, _, _ => rfl
  | n + 1, t, a, b => by
    unfold MultiattrDisclosure.silenceIntegral silenceIntegral MultiattrDisclosure.rho rho
    rw [tau_toData]
    simp only [silenceIntegral_toData L n]
    rfl

lemma phi_toData (L : IID) (n : ℕ) :
    MultiattrDisclosure.phi (toData L) n = phi L n := by
  funext δ
  unfold MultiattrDisclosure.phi phi MultiattrDisclosure.numerator numerator MultiattrDisclosure.mass mass
  rw [tau_toData, silenceIntegral_toData, silenceIntegral_toData]

end V3Internal

private def toUp (L : IIDData) : VerrecchiaPalomarUpgrade.IIDData :=
  ⟨L.B, L.p, L.c, L.f, L.F⟩

private lemma toUp_valid {L : IIDData} (h : IsValidIID L) :
    VerrecchiaPalomarUpgrade.IsValidIID (toUp L) :=
  ⟨h.p_pos, h.c_pos, h.threshold_lt, h.cdf_zero, h.cdf_top, h.cdf_pos,
   h.density_cont, h.density_nonneg, h.derivative, h.centered⟩

private lemma physMass_toUp (L : IIDData) :
    ∀ n δ, VerrecchiaPalomarUpgrade.physMass (toUp L) n δ = physMass L n δ
  | 0, _ => rfl
  | n + 1, δ => by
      simp only [VerrecchiaPalomarUpgrade.physMass, physMass, physMass_toUp L n]
      rfl

private lemma physExcess_toUp (L : IIDData) :
    ∀ n δ, VerrecchiaPalomarUpgrade.physExcess (toUp L) n δ = physExcess L n δ
  | 0, _ => rfl
  | n + 1, δ => by
      simp only [VerrecchiaPalomarUpgrade.physExcess, physExcess,
        physMass_toUp L n, physExcess_toUp L n]
      rfl

private lemma physPhi_toUp (L : IIDData) (n : ℕ) :
    VerrecchiaPalomarUpgrade.phi (toUp L) n = physPhi L n := by
  funext δ
  simp only [VerrecchiaPalomarUpgrade.phi, physPhi, physMass_toUp, physExcess_toUp]

private lemma silenceIntegral_toUp (L : IIDData) :
    ∀ n t a b, VerrecchiaPalomarUpgrade.silenceIntegral (toUp L) n t a b =
      silenceIntegral L n t a b
  | 0, t, a, b => by simp [VerrecchiaPalomarUpgrade.silenceIntegral, silenceIntegral]
  | n + 1, t, a, b => by
      simp only [VerrecchiaPalomarUpgrade.silenceIntegral, silenceIntegral,
        silenceIntegral_toUp L n]
      rfl

private lemma phi_eq_up_ratio (L : IIDData) (n : ℕ) :
    phi L n = fun δ =>
      VerrecchiaPalomarUpgrade.normNumerator (toUp L) n δ /
        VerrecchiaPalomarUpgrade.normMass (toUp L) n δ := by
  funext δ
  simp only [phi, numerator, mass, VerrecchiaPalomarUpgrade.normNumerator,
    VerrecchiaPalomarUpgrade.normMass, silenceIntegral_toUp L n]
  rfl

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
  have hMain := V3Internal.verrecchia_ftc_phase_transition_and_three_concrete_laws
  have hU_eq : U = V3Internal.toData V3Internal.U := rfl
  have hLin_eq : linearLaw = V3Internal.toData V3Internal.linearLaw := rfl
  refine ⟨?_, ?_, V3Internal.toData_valid V3Internal.U,
    V3Internal.toData_valid V3Internal.linearLaw, ?_, ?_, ?_⟩
  · intro L n hv
    have hUp := toUp_valid hv
    obtain ⟨hpref, hratio, hphi0_up, hder_up, hnder_up, hend_up, heqm_up⟩ :=
      VerrecchiaPalomarUpgrade.general_verrecchia_slope_and_silence_equilibrium (toUp L) hUp n
    have hphys_eq := physPhi_toUp L n
    have hphi_ratio := phi_eq_up_ratio L n
    have hgam_eq : VerrecchiaPalomarUpgrade.gamma (toUp L) n = gamma L n := rfl
    have htau_eq : VerrecchiaPalomarUpgrade.τ (toUp L) = τ L := rfl
    have hD : 0 ≤ L.B - τ L := le_of_lt (sub_pos.mpr hv.threshold_lt)
    have heq_on : ∀ δ ≤ L.B - τ L, phi L n δ = physPhi L n δ := by
      intro δ hδ
      rw [hphi_ratio, ← hphys_eq]
      exact hratio δ hδ
    have hphys0 : physPhi L n 0 = 0 := by rw [← hphys_eq]; exact hphi0_up
    have hphi0 : phi L n 0 = 0 := by rw [heq_on 0 hD, hphys0]
    have hder_phys : HasDerivAt (physPhi L n) (gamma L n) 0 := by
      rw [← hphys_eq, ← hgam_eq]; exact hder_up
    have hder_phi : HasDerivAt (phi L n) (gamma L n) 0 := by
      rw [hphi_ratio, ← hgam_eq]; exact hnder_up
    refine ⟨hpref, heq_on, hphi0, hphys0, hder_phi, hder_phys, ?_, ?_, ?_⟩
    · intro hn
      rw [← hphys_eq]
      exact hend_up hn
    · intro hn hγ
      obtain ⟨δ, hδ0, hδhi, hsil⟩ := heqm_up hn hγ
      refine ⟨δ, hδ0, hδhi, hsil.1, ?_⟩
      simpa [IsSilenceEquilibrium, ← hphys_eq, toUp] using hsil.2
    · intro hγ hend_sub
      let Li := V3Internal.ofData L hv
      have htd : V3Internal.toData Li = L := by cases L; rfl
      have hphi_li : V3Internal.phi Li n = phi L n := by
        rw [← V3Internal.phi_toData Li n, htd]
      have hcont_phys : ContinuousOn (physPhi L n) (Set.Icc 0 (L.B - τ L)) := by
        rw [← hphys_eq]
        refine ContinuousOn.div
          (VerrecchiaPalomarUpgrade.physExcess_continuous (toUp L) hUp n).continuousOn
          (VerrecchiaPalomarUpgrade.physMass_continuous (toUp L) hUp n).continuousOn ?_
        intro δ hδ
        exact ne_of_gt (lt_of_lt_of_le (pow_pos hUp.F_tau_pos n)
          (VerrecchiaPalomarUpgrade.physMass_bounds (toUp L) hUp n δ hδ.1).1)
      have hcont_phi : ContinuousOn (phi L n) (Set.Icc 0 (L.B - τ L)) :=
        hcont_phys.congr fun δ hδ => heq_on δ hδ.2
      have hres := V3Internal.iid_supercritical_fixed_point Li n
        (by rw [hphi_li]; exact hcont_phi)
        (by rw [hphi_li]; exact hphi0)
        (by rw [hphi_li]; exact hder_phi)
        hγ
        (by rw [hphi_li]; exact hend_sub)
      obtain ⟨δ, hδ⟩ := hres
      exact ⟨δ, hδ.1, by rw [← hphi_li]; exact hδ.2⟩
  · obtain ⟨Li, hfl, hg, hz, hd, hend, hno⟩ := hMain.2.1
    refine ⟨V3Internal.toData Li, V3Internal.toData_valid Li, hfl, hg,
      by simpa [V3Internal.phi_toData] using hz,
      by simpa [V3Internal.phi_toData] using hd,
      by simpa [V3Internal.phi_toData] using hend, ?_⟩
    intro ⟨δ, hδ1, hδ2⟩
    exact hno ⟨δ, hδ1, by simpa [V3Internal.phi_toData] using hδ2⟩
  · obtain ⟨g2, z2, d2, u2, n2⟩ := hMain.2.2.1
    have hp := V3Internal.phi_toData V3Internal.U 2
    refine ⟨by simpa [hU_eq] using g2, by simpa [hU_eq, hp] using z2, by simpa [hU_eq, hp] using d2, ?_, ?_⟩
    · intro δ hδ; simpa [hU_eq, hp] using u2 δ hδ
    · rintro ⟨δ, h1, h2⟩; exact n2 ⟨δ, h1, by simpa [hU_eq, hp] using h2⟩
  · obtain ⟨g3, z3, d3, e3, nu3, uniq3, r, hr, hpr, hfp, hiff⟩ := hMain.2.2.2.1
    have hp := V3Internal.phi_toData V3Internal.U 3
    refine ⟨by simpa [hU_eq] using g3, by simpa [hU_eq, hp] using z3, by simpa [hU_eq, hp] using d3,
      by simpa [hU_eq, hp] using e3, ?_, ?_, r, hr, hpr, ?_, ?_⟩
    · intro hu; exact nu3 (fun δ hδ => by simpa [hU_eq, hp] using hu δ hδ)
    · obtain ⟨δ, ⟨h1, h2⟩, hun⟩ := uniq3
      refine ⟨δ, ⟨h1, by simpa [hU_eq, hp] using h2⟩, fun y ⟨hy1, hy2⟩ =>
        hun y ⟨hy1, by simpa [hU_eq, hp] using hy2⟩⟩
    · exact ⟨by simpa [hU_eq] using hfp.1, by simpa [hU_eq, hp] using hfp.2⟩
    · intro δ hδ; simpa [hU_eq, hp] using hiff δ hδ
  · obtain ⟨gl, zl, dl, el, nul, uniql, r, hr, hpr, hfp, hiff⟩ := hMain.2.2.2.2
    have hp := V3Internal.phi_toData V3Internal.linearLaw 2
    refine ⟨by simpa [hLin_eq] using gl, by simpa [hLin_eq, hp] using zl, by simpa [hLin_eq, hp] using dl,
      by simpa [hLin_eq, hp] using el, ?_, ?_, r, hr, hpr, ?_, ?_⟩
    · intro hu; exact nul (fun δ hδ => by simpa [hLin_eq, hp] using hu δ hδ)
    · obtain ⟨δ, ⟨h1, h2⟩, hun⟩ := uniql
      refine ⟨δ, ⟨h1, by simpa [hLin_eq, hp] using h2⟩, fun y ⟨hy1, hy2⟩ =>
        hun y ⟨hy1, by simpa [hLin_eq, hp] using hy2⟩⟩
    · exact ⟨by simpa [hLin_eq] using hfp.1, by simpa [hLin_eq, hp] using hfp.2⟩
    · intro δ hδ; simpa [hLin_eq, hp] using hiff δ hδ

namespace CarbonUnified

private theorem cutFacts :
    5 * cutoffP ^ 2 - 39 * cutoffP - 106 = 0 ∧
    63 + 11 * (cutoffP - 19 / 5) = cutoffP * (7 + (cutoffP - 19 / 5)) ∧
    993 / 100 < cutoffP ∧ cutoffP < 10 := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ 3641 by norm_num)
  have n := Real.sqrt_nonneg (3641 : ℝ)
  have l : (603 : ℝ) / 10 < Real.sqrt 3641 := by nlinarith
  have u : Real.sqrt 3641 < 61 := by nlinarith
  unfold cutoffP
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem moment (z : ℝ) (hm : 0 < massM z) :
    numN z < z * massM z := by
  obtain ⟨e, _, l, _⟩ := cutFacts
  by_cases h : cutoffP < z
  · simp only [massM, numN, if_pos h, upperH]
    rcases le_total 7 (z - 19 / 5) with k | k
    · rw [min_eq_left k]; linarith
    · rw [min_eq_right k]
      have d := mul_pos (sub_pos.mpr h)
        (show 0 < z + cutoffP - 39 / 5 by linarith)
      nlinarith only [d, e]
  · simp [massM, h] at hm

private theorem silence (a w : ℝ) (hp : CarbonParams a w) (Q : ℝ) :
    ¬ CredibleSilenceNeologism a w Q := by
  rintro ⟨hm, h⟩
  have hq := (le_div_iff₀ hm).mp h
  unfold silenceMass silenceNumerator at hq
  unfold silenceMass at hm
  obtain ⟨_, _, l, u⟩ := cutFacts
  have ha : a ≤ 1 := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hw : 0 < 1 - w := by
    rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  by_cases hb : cutoffP < Q - cutoffB
  · have b : 1677 / 100 < Q := by unfold cutoffB at hb; linarith
    have e : massM (Q - a) = 14 ∧ numN (Q - a) = 140 := by
      have j : cutoffP < Q - a := by linarith
      have k : 7 ≤ Q - a - 19 / 5 := by linarith
      norm_num [massM, numN, j, upperH, min_eq_left k]
    rw [e.1, e.2] at hq
    have f : 7 ≤ massM (Q - cutoffB) ∧ massM (Q - cutoffB) ≤ Q - 91 / 25 ∧
        numN (Q - cutoffB) = 11 * massM (Q - cutoffB) - 14 := by
      simp only [massM, numN, if_pos hb, upperH]
      unfold cutoffB
      have v : 0 ≤ min 7 (Q - 171 / 25 - 19 / 5) :=
        le_min (by norm_num) (by linarith)
      have j := min_le_right (7 : ℝ) (Q - 171 / 25 - 19 / 5)
      exact ⟨by linarith, by linarith, by ring⟩
    obtain ⟨m, k, n⟩ := f
    rw [n] at hq
    have d := mul_nonneg (sub_nonneg.mpr b.le) (sub_nonneg.mpr m)
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      nlinarith only [hq, d, k, b]
  · have z : massM (Q - cutoffB) = 0 := by simp [massM, hb]
    have n : numN (Q - cutoffB) = 0 := by simp [numN, hb]
    rw [z, n] at hq
    rw [z] at hm
    have p : 0 < massM (Q - a) := by
      apply pos_of_mul_pos_right _ hw.le
      linarith
    have d := mul_lt_mul_of_pos_left (moment _ p) hw
    nlinarith only [d, hq]

private theorem coordOne (a w : ℝ) (hp : CarbonParams a w) (x q : ℝ) :
    ¬ CredibleCoord1Neologism a w x q := by
  rintro ⟨hx, hm, h⟩
  have hq := (le_div_iff₀ hm).mp h
  obtain ⟨_, _, l, u⟩ := cutFacts
  have ha : a ≤ 1 := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have xl : 9 ≤ x := by rcases hx with rfl | rfl <;> norm_num
  have xu : x ≤ 11 := by rcases hx with rfl | rfl <;> norm_num
  by_cases hb : cutoffB < q
  · by_cases j : q ≤ 10
    · have b : 171 / 25 < q := hb
      have lo : 9 / 2 ≤ hits x a q := by
        unfold hits lengthBelow
        rw [if_pos (show a < q by linarith)]
        refine le_min (by norm_num) (le_trans ?_ (le_max_right _ _))
        linarith
      have hi : hits x cutoffB q ≤ 41 / 10 := by
        unfold hits lengthBelow
        rw [if_pos hb]
        refine le_trans (min_le_right _ _) (max_le (by norm_num) ?_)
        unfold cutoffB
        linarith
      have d := (mul_lt_mul_of_pos_right hb hm).trans_le hq
      unfold partialMass partialNumerator at d
      unfold cutoffB at hi d
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith only [d, lo, hi]
    · have d := (mul_lt_mul_of_pos_right (lt_of_not_ge j) hm).trans_le hq
      have p : 0 ≤ hits x a q := by
        unfold hits lengthBelow
        split
        · exact le_min (by norm_num) (le_max_left _ _)
        · exact le_rfl
      unfold partialMass partialNumerator at d
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith only [d, p]
  · have z : hits x cutoffB q = 0 := by simp [hits, hb]
    have k : a < q := by
      by_contra hn
      have e : hits x a q = 0 := by simp [hits, hn]
      simp [partialMass, z, e] at hm
    have d := (mul_lt_mul_of_pos_right k hm).trans_le hq
    unfold partialMass partialNumerator at d
    rw [z] at d
    nlinarith only [d]


private theorem stable : MenuStability := by
  intro Θ S inst w v A B C a b hab _ he nt s hs hn
  have e : StrictPool A B C a b s = Pool b s := by
    ext t
    change (b t = s ∧ A (a t) - C t (a t) < B (b t) - C t (b t)) ↔ b t = s
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rcases (he.1 t (a t)).eq_or_lt with k | k
    · have j := nt t (a t) k (show Improves A B (b t) by rw [h]; exact hs)
      unfold Improves at j
      linarith
    · linarith [hab (a t)]
  rw [e]
  exact ⟨hn, rfl, he.2 s hn⟩


private theorem means (a w : ℝ) (hp : CarbonParams a w) (s : Fin 2) :
    bayesPoolMean (carbonWeight a w) (carbonVal a) (Pool carbonMenuChoice s) =
      carbonPoolMenu s := by
  obtain ⟨e, _, l, h⟩ := cutFacts
  have u : (Finset.univ : Finset CarbonType) =
      {(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)} := by
    ext ⟨i,b⟩
    fin_cases i <;> cases b <;> simp
  unfold bayesPoolMean
  refine (div_eq_iff (ne_of_gt ?_)).2 ?_
  all_goals
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases s <;>
      norm_num [u, Pool, carbonMenuChoice, carbonWeight, carbonVal, carbonRegionMass,
        carbonRegionX1, carbonPoolMenu, menu, priorTarget] <;> nlinarith only [e, l, h]

theorem unified_carbon_game_farrell_failure_and_menu_equilibrium (G : CarbonInstance) :
    let a := G.a; let w := G.w; let c₂ := G.c₂
    (5 * cutoffP ^ 2 - 39 * cutoffP - 106 = 0 ∧
      63 + 11 * (cutoffP - 19 / 5) = cutoffP * (7 + (cutoffP - 19 / 5))) ∧
    (1 - w) * a + w * 10 = priorTarget ∧
    (NoProfitableRevealY a w c₂ ↔ 63 / 20 ≤ c₂) ∧
    (c₂ < 63 / 20 → ¬ NoProfitableRevealY a w c₂ ∧ 0 < deviationGain a w c₂ 10) ∧
    (∀ Q, ¬ CredibleSilenceNeologism a w Q) ∧
    (∀ x q, ¬ CredibleCoord1Neologism a w x q) ∧
    (∀ r q, 0 ≤ r → ¬ CredibleCoord2Neologism r q) ∧
    (∀ x y c d U Q, ¬ CredibleFullNeologism x y c d U Q) ∧ MenuStability ∧
    (∀ t, 0 < carbonWeight a w t) ∧ (∀ s, Improves carbonBaseMenu carbonPoolMenu s) ∧
    (∀ t, Optimal carbonBaseMenu (carbonMenuCost t) (carbonMenuChoice t)) ∧
    IsBayesianMenuEquilibrium (carbonWeight a w) (carbonVal a)
      carbonMenuCost carbonPoolMenu carbonMenuChoice ∧
    (∀ t, NoBoundaryTie carbonBaseMenu carbonPoolMenu (carbonMenuCost t) (carbonMenuChoice t)) ∧
    (∀ s, (StrictPool carbonBaseMenu carbonPoolMenu carbonMenuCost carbonMenuChoice carbonMenuChoice s).Nonempty ∧
      bayesPoolMean (carbonWeight a w) (carbonVal a)
        (StrictPool carbonBaseMenu carbonPoolMenu carbonMenuCost carbonMenuChoice carbonMenuChoice s) = carbonPoolMenu s) ∧
    ((∀ s, tieA s ≤ tieB s) ∧ Optimal tieA (fun _ => 0) 2 ∧ Optimal tieB (fun _ => 0) 1 ∧
      Improves tieA tieB 1 ∧ StrictPool tieA tieB (fun (_ : PUnit) (_ : Fin 3) => 0)
        (fun _ => 2) (fun _ => 1) 1 ≠ Pool (fun (_ : PUnit) => (1 : Fin 3)) 1) := by
  rcases G with ⟨a,w,c,hp⟩
  dsimp only
  obtain ⟨e,f,l,u⟩ := cutFacts
  have pr : (1-w)*a+w*10 = priorTarget := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [priorTarget]
  have ic : NoProfitableRevealY a w c ↔ 63 / 20 ≤ c := by
    have ha : a ≤ 10 := by rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
    simp only [NoProfitableRevealY, deviationGain, pr, priorTarget]
    constructor
    · intro h; linarith [h 10 (Or.inr rfl)]
    · rintro hc y (rfl | rfl) <;> linarith
  have imp : ∀ s, Improves carbonBaseMenu carbonPoolMenu s := by
    intro s; unfold Improves carbonBaseMenu carbonPoolMenu menu cutoffB priorTarget; linarith
  have opt : ∀ k t, Optimal (menu k) (carbonMenuCost t) (carbonMenuChoice t) := by
    rintro k ⟨i,b⟩ s
    fin_cases i <;> fin_cases s <;> norm_num [menu, carbonMenuCost, carbonMenuChoice] <;> linarith
  have eqm : IsBayesianMenuEquilibrium (carbonWeight a w) (carbonVal a)
      carbonMenuCost carbonPoolMenu carbonMenuChoice := ⟨opt _, fun s _ => means a w hp s⟩
  have nt : ∀ t, NoBoundaryTie carbonBaseMenu carbonPoolMenu (carbonMenuCost t) (carbonMenuChoice t) :=
    fun _ s _ _ => imp s
  refine ⟨⟨e,f⟩, pr, ic, ?_, silence a w hp, coordOne a w hp, ?_, ?_, stable,
    ?_, imp, opt _, eqm, nt, ?_, ?_⟩
  · intro h
    refine ⟨fun k => (not_le.mpr h) (ic.mp k), ?_⟩
    rw [deviationGain, pr, priorTarget]; linarith
  · rintro r q hr ⟨_,hm,h⟩
    have j := (le_div_iff₀ hm).mp h
    nlinarith only [j, moment _ hm, mul_nonneg hr hm.le]
  · rintro x y d k U Q ⟨h₁,h₂,h₃⟩; linarith
  · rintro ⟨i,b⟩
    unfold carbonWeight
    apply mul_pos
    · fin_cases i <;> norm_num [carbonRegionMass] <;> linarith
    · cases b <;> rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  · intro s
    have hn : (Pool carbonMenuChoice s).Nonempty := by
      fin_cases s
      · exact ⟨(0,false), by simp [Pool, carbonMenuChoice]⟩
      · exact ⟨(2,false), by simp [Pool, carbonMenuChoice]⟩
    have h := stable (carbonWeight a w) (carbonVal a) carbonBaseMenu carbonPoolMenu
      carbonMenuCost carbonMenuChoice carbonMenuChoice (fun r => (imp r).le) (opt _) eqm nt s (imp s) hn
    exact ⟨h.1,h.2.2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s <;> norm_num [tieA,tieB]
    · intro s; fin_cases s <;> norm_num [tieA]
    · intro s; fin_cases s <;> norm_num [tieB]
    · norm_num [Improves,tieA,tieB]
    · intro h
      have p : PUnit.unit ∈ Pool (fun (_ : PUnit) => (1 : Fin 3)) 1 := rfl
      rw [← h] at p
      norm_num [StrictPool,tieA,tieB] at p



end CarbonUnified

private def toMaskU : CarbonUnified.FourMask → VerrecchiaPalomarUpgrade.Mask
  | (false, false) => .empty
  | (true, false) => .attr1
  | (false, true) => .attr2
  | (true, true) => .both

private def ofMaskU : VerrecchiaPalomarUpgrade.Mask → CarbonUnified.FourMask
  | .empty => (false, false)
  | .attr1 => (true, false)
  | .attr2 => (false, true)
  | .both => (true, true)

private lemma to_of_maskU (m : VerrecchiaPalomarUpgrade.Mask) : toMaskU (ofMaskU m) = m := by
  cases m <;> rfl

private lemma of_to_maskU (m : CarbonUnified.FourMask) : ofMaskU (toMaskU m) = m := by
  rcases m with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl

private lemma toMaskU_inj {m1 m2 : CarbonUnified.FourMask} (h : toMaskU m1 = toMaskU m2) :
    m1 = m2 := by
  rw [← of_to_maskU m1, ← of_to_maskU m2, h]

private lemma cost_bridge (a c₂ : ℝ) (ha1 : a ≤ 1) (t : CarbonUnified.CarbonBox)
    (m : CarbonUnified.FourMask) :
    (CarbonUnified.carbonGame4 a c₂).cost t m =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).cost t (toMaskU m) := by
  rcases m with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;>
    simp [CarbonUnified.TwoAttrGameData.cost, VerrecchiaPalomarUpgrade.TwoAttrGame.cost,
      CarbonUnified.carbonGame4, VerrecchiaPalomarUpgrade.carbonGame, toMaskU]

private lemma cert_bridge (a c₂ : ℝ) (ha1 : a ≤ 1) (t : CarbonUnified.CarbonBox)
    (m : CarbonUnified.FourMask) :
    (CarbonUnified.carbonGame4 a c₂).cert t m =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).cert t (toMaskU m) := by
  rcases m with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;>
    simp [CarbonUnified.TwoAttrGameData.cert, VerrecchiaPalomarUpgrade.TwoAttrGame.cert,
      CarbonUnified.carbonGame4, VerrecchiaPalomarUpgrade.carbonGame, toMaskU]

private lemma basePrice_bridge (a : ℝ) (m : CarbonUnified.FourMask)
    (c : Option ℝ × Option ℝ) :
    CarbonUnified.carbonBasePrice4 a m c =
      VerrecchiaPalomarUpgrade.carbonBasePrice a (toMaskU m) c := by
  rcases m with ⟨b1, b2⟩
  rcases c with ⟨o1, o2⟩
  cases b1 <;> cases b2 <;> cases o1 <;> cases o2 <;>
    rfl

private lemma menuPrice_bridge (m : CarbonUnified.FourMask)
    (c : Option ℝ × Option ℝ) :
    CarbonUnified.carbonMenuPrice4 m c =
      VerrecchiaPalomarUpgrade.carbonMenuPrice (toMaskU m) c := by
  rcases m with ⟨b1, b2⟩
  rcases c with ⟨o1, o2⟩
  cases b1 <;> cases b2 <;> cases o1 <;> cases o2 <;>
    rfl

private lemma baseStrat_bridge (t : CarbonUnified.CarbonBox) :
    toMaskU (CarbonUnified.carbonBaseStrat4 t) =
      VerrecchiaPalomarUpgrade.carbonBaseStrat t := by
  unfold CarbonUnified.carbonBaseStrat4 VerrecchiaPalomarUpgrade.carbonBaseStrat
  split_ifs <;> rfl

private lemma menuStrat_bridge (t : CarbonUnified.CarbonBox) :
    toMaskU (CarbonUnified.carbonMenuStrat4 t) =
      VerrecchiaPalomarUpgrade.carbonMenuStrat t := by
  unfold CarbonUnified.carbonMenuStrat4 VerrecchiaPalomarUpgrade.carbonMenuStrat
  split_ifs <;> rfl

private lemma pbe_bridge (a c₂ : ℝ) (ha1 : a ≤ 1)
    (σ4 : CarbonUnified.CarbonBox → CarbonUnified.FourMask)
    (σu : CarbonUnified.CarbonBox → VerrecchiaPalomarUpgrade.Mask)
    (P4 : CarbonUnified.FourMask → Option ℝ × Option ℝ → ℝ)
    (Pu : VerrecchiaPalomarUpgrade.Mask → Option ℝ × Option ℝ → ℝ)
    (hσ : ∀ t, toMaskU (σ4 t) = σu t)
    (hP : ∀ m c, P4 m c = Pu (toMaskU m) c)
    (hu : VerrecchiaPalomarUpgrade.IsStrictPBE
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1) σu Pu) :
    CarbonUnified.IsStrictPBE4 (CarbonUnified.carbonGame4 a c₂) σ4 P4 := by
  have hw_eq : ∀ t, (CarbonUnified.carbonGame4 a c₂).weight t =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).weight t := fun _ => rfl
  have htot_eq : ∀ t, (CarbonUnified.carbonGame4 a c₂).totalVal t =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).totalVal t := fun _ => rfl
  have hpay_eq : ∀ t m, (CarbonUnified.carbonGame4 a c₂).payoff P4 t m =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).payoff Pu t (toMaskU m) := by
    intro t m
    simp only [CarbonUnified.TwoAttrGameData.payoff, VerrecchiaPalomarUpgrade.TwoAttrGame.payoff,
      hP, cert_bridge a c₂ ha1, cost_bridge a c₂ ha1]
  refine ⟨fun t => by rw [hw_eq]; exact (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).weight_pos t,
    ?_, ?_, ?_⟩
  · intro t m hne
    have hne' : toMaskU m ≠ σu t := by
      rw [← hσ t]; exact fun h => hne (toMaskU_inj h)
    have hlt := hu.sender_opt t (toMaskU m) hne'
    simpa [hpay_eq, hσ] using hlt
  · intro m c pool hne
    have hpool : Finset.univ.filter (fun t => σ4 t = m ∧ (CarbonUnified.carbonGame4 a c₂).cert t m = c) =
        Finset.univ.filter (fun t => σu t = toMaskU m ∧
          (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).cert t (toMaskU m) = c) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hσ t, cert_bridge a c₂ ha1]
      exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg toMaskU h1, h2⟩, fun ⟨h1, h2⟩ => ⟨toMaskU_inj h1, h2⟩⟩
    have hne' : (Finset.univ.filter (fun t => σu t = toMaskU m ∧
        (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).cert t (toMaskU m) = c)).Nonempty := by
      simpa only [pool, hpool] using hne
    have hb := hu.on_path_bayes (toMaskU m) c hne'
    dsimp only [pool]
    rw [hpool]
    simpa only [hw_eq, hP, htot_eq] using hb
  · intro m c ⟨t₀, ht₀⟩
    rw [cert_bridge a c₂ ha1] at ht₀
    obtain ⟨I, hIne, hIc, hIsum⟩ := hu.supported_beliefs (toMaskU m) c ⟨t₀, ht₀⟩
    refine ⟨I, hIne, fun t ht => by rw [cert_bridge a c₂ ha1]; exact hIc t ht, ?_⟩
    simpa only [hw_eq, hP, htot_eq] using hIsum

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
  have hOld := CarbonUnified.unified_carbon_game_farrell_failure_and_menu_equilibrium
    ⟨1, 13 / 20, 63 / 20, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨?_, hOld.2.2.2.2.2.2.2.2.1,
    hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  intro a c₂ ha0 ha1 hlo hhi
  obtain ⟨hpbe_b, hon, hno_neo, hmenu_supp, hpbe_m, hgain, hwelf⟩ :=
    VerrecchiaPalomarUpgrade.unified_carbon_single_game_neologism_and_menu_resolution
      a c₂ ha0 ha1 hlo hhi
  have hpay_b : ∀ t, (CarbonUnified.carbonGame4 a c₂).payoff (CarbonUnified.carbonBasePrice4 a) t
      (CarbonUnified.carbonBaseStrat4 t) =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).payoff
        (VerrecchiaPalomarUpgrade.carbonBasePrice a) t
        (VerrecchiaPalomarUpgrade.carbonBaseStrat t) := by
    intro t
    simp only [CarbonUnified.TwoAttrGameData.payoff, VerrecchiaPalomarUpgrade.TwoAttrGame.payoff,
      basePrice_bridge, cert_bridge a c₂ ha1, cost_bridge a c₂ ha1, baseStrat_bridge]
  have hpay_m : ∀ t, (CarbonUnified.carbonGame4 a c₂).payoff CarbonUnified.carbonMenuPrice4 t
      (CarbonUnified.carbonMenuStrat4 t) =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).payoff
        VerrecchiaPalomarUpgrade.carbonMenuPrice t
        (VerrecchiaPalomarUpgrade.carbonMenuStrat t) := by
    intro t
    simp only [CarbonUnified.TwoAttrGameData.payoff, VerrecchiaPalomarUpgrade.TwoAttrGame.payoff,
      menuPrice_bridge, cert_bridge a c₂ ha1, cost_bridge a c₂ ha1, menuStrat_bridge]
  have hw_eq : ∀ t, (CarbonUnified.carbonGame4 a c₂).weight t =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).weight t := fun _ => rfl
  have htot_eq : ∀ t, (CarbonUnified.carbonGame4 a c₂).totalVal t =
      (VerrecchiaPalomarUpgrade.carbonGame a c₂ ha1).totalVal t := fun _ => rfl
  refine ⟨pbe_bridge a c₂ ha1 _ _ _ _ baseStrat_bridge (basePrice_bridge a) hpbe_b,
    ?_, ?_, ?_,
    pbe_bridge a c₂ ha1 _ _ _ _ menuStrat_bridge menuPrice_bridge hpbe_m,
    fun t => by rw [hpay_b, hpay_m]; exact hgain t,
    by simpa only [hw_eq, hpay_b, hpay_m] using hwelf⟩
  · intro m
    obtain ⟨t, ht⟩ := hon (toMaskU m)
    exact ⟨t, toMaskU_inj (by rw [baseStrat_bridge, ht])⟩
  · intro m c p I hcred
    apply hno_neo (toMaskU m) c p I
    rcases hcred with ⟨h1, h2, h3, h4, ⟨t₁, ht₁, hs₁⟩, h6⟩
    refine ⟨h1,
      fun t ht => by rw [← cert_bridge a c₂ ha1]; exact h2 t ht,
      fun t ht => by simpa only [hpay_b t, cost_bridge a c₂ ha1] using h3 t ht,
      fun t hc hs => h4 t (by rw [cert_bridge a c₂ ha1]; exact hc)
        (by simpa only [hpay_b t, cost_bridge a c₂ ha1] using hs),
      ⟨t₁, ht₁, by simpa only [hpay_b t₁, cost_bridge a c₂ ha1] using hs₁⟩,
      by simpa only [hw_eq, htot_eq] using h6⟩
  · intro t
    unfold CarbonUnified.carbonMenuStrat4
    split_ifs <;> simp

end

end MultiattrDisclosure
