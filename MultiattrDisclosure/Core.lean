module

public import Mathlib

@[expose] public section

noncomputable section

open Finset
open Filter
open scoped BigOperators Topology Classical

namespace MultiattrDisclosure.Core
/- ================================================================
   T1. Finite verifiable disclosure
   ================================================================ -/

namespace T1

abbrev Mask (K : ℕ) := Finset (Fin K)

variable {K : ℕ} {Θ : Type} [Fintype Θ]

structure Game (K : ℕ) (Θ : Type) [Fintype Θ] where
  x : Θ → Fin K → ℝ
  cost : Θ → Mask K → ℝ
  weight : Θ → ℝ
  weight_pos : ∀ t, 0 < weight t
  weight_sum : ∑ t, weight t = 1

variable (G : Game K Θ)

def value (t : Θ) : ℝ :=
  ∑ i, G.x t i

def Same (s : Mask K) (t u : Θ) : Prop :=
  ∀ i ∈ s, G.x t i = G.x u i

abbrev Price (K : ℕ) (Θ : Type) :=
  Θ → Mask K → ℝ

def Public (P : Price K Θ) : Prop :=
  ∀ t u s, Same G s t u → P t s = P u s

def Feasible (P : Price K Θ) : Prop :=
  ∀ t s, ∃ l h : Θ,
    Same G s t l ∧ Same G s t h ∧
    value G l ≤ P t s ∧ P t s ≤ value G h

def Best (P : Price K Θ) (t : Θ) (a : Mask K) : Prop :=
  ∀ s : Mask K,
    P t s - G.cost t s ≤ P t a - G.cost t a ∧
    (P t s - G.cost t s = P t a - G.cost t a →
      s.card ≤ a.card)

def Bayes (P : Price K Θ) (σ : Θ → Mask K) : Prop :=
  ∀ t s,
    (∑ u : Θ,
      if σ u = s ∧ Same G s t u then
        G.weight u * (value G u - P t s)
      else 0) = 0

def PBE (P : Price K Θ) (σ : Θ → Mask K) : Prop :=
  Public G P ∧ Feasible G P ∧
  Bayes G P σ ∧ ∀ t, Best G P t (σ t)

structure Floor (p : Price K Θ) : Prop where
  attained : ∀ t s, ∃ u,
    Same G s t u ∧ value G u = p t s
  lower : ∀ t s u, Same G s t u → p t s ≤ value G u

theorem floor_exists :
    ∃ p : Price K Θ, Floor G p := by
  classical
  have h : ∀ t : Θ, ∀ s : Mask K, ∃ u : Θ,
      Same G s t u ∧
      ∀ v, Same G s t v → value G u ≤ value G v := by
    intro t s
    let A := Finset.univ.filter (fun u => Same G s t u)
    have ht : t ∈ A := by
      unfold A
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      intro i _
      rfl
    obtain ⟨u, hu, hm⟩ :=
      Finset.exists_min_image A (value G) ⟨t, ht⟩
    refine ⟨u, (Finset.mem_filter.mp hu).2, ?_⟩
    intro v hv
    exact hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  choose l hl hm using h
  refine ⟨fun t s => value G (l t s), ?_⟩
  constructor
  · intro t s
    exact ⟨l t s, hl t s, rfl⟩
  · intro t s u hu
    exact hm t s u hu

theorem full_same (t u : Θ)
    (h : Same G Finset.univ t u) :
    value G t = value G u := by
  unfold value
  apply Finset.sum_congr rfl
  intro i hi
  exact h i hi

theorem full_price (P : Price K Θ)
    (hP : Feasible G P) (t : Θ) :
    P t Finset.univ = value G t := by
  obtain ⟨l, h, hl, hh, hlo, hhi⟩ :=
    hP t Finset.univ
  rw [← full_same G t l hl] at hlo
  rw [← full_same G t h hh] at hhi
  exact le_antisymm hhi hlo

theorem floor_feasible (p : Price K Θ)
    (hp : Floor G p) :
    Feasible G p := by
  intro t s
  obtain ⟨u, hu, he⟩ := hp.attained t s
  exact ⟨u, u, hu, hu, he.le, he.ge⟩

theorem floor_public (p : Price K Θ)
    (hp : Floor G p) :
    Public G p := by
  intro t u s h
  obtain ⟨a, ha, ea⟩ := hp.attained t s
  obtain ⟨b, hb, eb⟩ := hp.attained u s
  apply le_antisymm
  · rw [← eb]
    apply hp.lower
    intro i hi
    exact (h i hi).trans (hb i hi)
  · rw [← ea]
    apply hp.lower
    intro i hi
    exact (h i hi).symm.trans (ha i hi)

def Marginal (p : Price K Θ) : Prop :=
  ∀ t s, s ≠ Finset.univ →
    p t s - G.cost t s ≤
      value G t - G.cost t Finset.univ

theorem unraveling_iff (p : Price K Θ)
    (hp : Floor G p) :
    (∃ P : Price K Θ,
      PBE G P (fun _ => Finset.univ)) ↔
      Marginal G p := by
  constructor
  · rintro ⟨P, _, hfea, _, hbest⟩
    intro t s _
    obtain ⟨l, _, hl, _, hlo, _⟩ := hfea t s
    have hmin := hp.lower t s l hl
    have hb := (hbest t s).1
    change P t s - G.cost t s ≤
      P t Finset.univ - G.cost t Finset.univ at hb
    rw [full_price G P hfea t] at hb
    linarith
  · intro hm
    have hf := floor_feasible G p hp
    refine ⟨p, floor_public G p hp, hf, ?_, ?_⟩
    · intro t s
      apply Finset.sum_eq_zero
      intro u _
      by_cases h : (Finset.univ : Mask K) = s ∧ Same G s t u
      · rw [if_pos h]
        have hs : (Finset.univ : Mask K) = s := h.1
        subst s
        rw [full_price G p hf t, ← full_same G t u h.2]
        ring
      · rw [if_neg h]
    · intro t s
      constructor
      · by_cases hs : s = Finset.univ
        · subst s
          exact le_rfl
        · change p t s - G.cost t s ≤
            p t Finset.univ - G.cost t Finset.univ
          rw [full_price G p hf t]
          exact hm t s hs
      · intro _
        exact Finset.card_le_card (Finset.subset_univ s)

/- The K = 2 global-cost counterexample. -/

def bundleCost (x y : ℝ) : ℝ :=
  (x + y) / 5 + 9 * min x y / 10

theorem bundle_bound (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bundleCost x y ∧
    bundleCost x y ≤ 13 / 20 * (x + y) := by
  unfold bundleCost
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    constructor <;> linarith
  · rw [min_eq_right h]
    constructor <;> linarith

theorem bundle_gap (x y : ℝ) :
    4 / 5 * max x y -
      (x + y - bundleCost x y) = min x y / 10 := by
  unfold bundleCost
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem bundle_failure (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    x + y - bundleCost x y < 4 / 5 * max x y := by
  have h := bundle_gap x y
  have hp : 0 < min x y := lt_min hx hy
  linarith

/- K = 1. Both disclosure and silence are optimal
   under their respective Bayesian prices. -/

theorem binary_coexistence :
    (∀ x : ℝ, x = 0 ∨ x = 1 →
      0 ≤ x - 3 * x / 4) ∧
    (∀ x : ℝ, x = 0 ∨ x = 1 →
      x - 3 * x / 4 < 1 / 2) ∧
    ((0 : ℝ) + 1) / 2 = 1 / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x hx
    rcases hx with rfl | rfl <;> norm_num
  · intro x hx
    rcases hx with rfl | rfl <;> norm_num

/- Three atoms with weights 8, 1, 1.
   s is the silence price.
   q is the price of the disclosure message.
   h and l are disclosure probabilities. -/

def ThreeAtomSystem (s q h l : ℝ) : Prop :=
  0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ l ∧ l ≤ 1 ∧
  4 ≤ q ∧
  s * (8 + (1 - h) + (1 - l)) =
    8 + 10 * (1 - h) + 4 * (1 - l) ∧
  q * (h + l) = 10 * h + 4 * l ∧
  (s < q → h = 1) ∧
  l = (if s ≤ q - 7 then 1 else 0)

theorem three_atom_no_equilibrium :
    ¬ ∃ s q h l : ℝ, ThreeAtomSystem s q h l := by
  rintro ⟨s, q, h, l, h0, h1, l0, l1,
    hq, hs, hb, hh, hl⟩
  have hs4 : s < 4 := by
    by_contra! he
    have hw : 0 ≤ 8 + (1 - h) + (1 - l) := by
      linarith
    have hp := mul_nonneg (sub_nonneg.mpr he) hw
    nlinarith only [hp, hs, h0]
  have heq : h = 1 := hh (by linarith)
  subst h
  by_cases hle : s ≤ q - 7
  · rw [if_pos hle] at hl
    subst l
    norm_num at hs hb
    linarith
  · rw [if_neg hle] at hl
    subst l
    norm_num at hs hb
    linarith

end T1

/- ================================================================
   T2. Flat prices, optimal masks, covariance
   ================================================================ -/

namespace T2

variable {I : Type} [Fintype I]

def positiveMask (w : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => 0 ≤ w i)

def gain (w : I → ℝ) : ℝ :=
  ∑ i, max (w i) 0

variable [DecidableEq I]

def score (w : I → ℝ) (s : Finset I) : ℝ :=
  ∑ i, if i ∈ s then w i else 0

def payoff (w : I → ℝ) (d : ℝ) (s : Finset I) : ℝ :=
  if s = ∅ then d else score w s

def choice (w : I → ℝ) (d : ℝ) : Finset I :=
  if positiveMask w ≠ ∅ ∧ d ≤ gain w then
    positiveMask w
  else ∅

theorem score_positiveMask (w : I → ℝ) :
    score w (positiveMask w) = gain w := by
  unfold score gain
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ w i
  · have hi : i ∈ positiveMask w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [if_pos hi, max_eq_left h]
  · have hi : i ∉ positiveMask w := by
      intro hm
      exact h (Finset.mem_filter.mp hm).2
    have hn : w i ≤ 0 := le_of_not_ge h
    rw [if_neg hi, max_eq_right hn]

theorem score_le_gain (w : I → ℝ) (s : Finset I) :
    score w s ≤ gain w := by
  unfold score gain
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem equality_subset (w : I → ℝ) (s : Finset I)
    (he : score w s = gain w) :
    s ⊆ positiveMask w := by
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra! hn
  have hlt : score w s < gain w := by
    unfold score gain
    apply Finset.sum_lt_sum
    · intro j _
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [if_pos hi, max_eq_right hn.le]
      exact hn
  exact (ne_of_lt hlt) he

theorem hard_optimal (w : I → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (s : Finset I) :
    payoff w d s ≤ payoff w d (choice w d) ∧
    (payoff w d s = payoff w d (choice w d) →
      s.card ≤ (choice w d).card) := by
  by_cases hc : positiveMask w ≠ ∅ ∧ d ≤ gain w
  · rw [choice, if_pos hc]
    rw [payoff, payoff, if_neg hc.1, score_positiveMask]
    by_cases hs : s = ∅
    · subst s
      simp [hc.2]
    · rw [if_neg hs]
      refine ⟨score_le_gain w s, ?_⟩
      intro he
      exact Finset.card_le_card (equality_subset w s he)
  · rw [choice, if_neg hc]
    by_cases hs : s = ∅
    · subst s
      simp
    · have hlt : score w s < d := by
        by_contra! hge
        have hgain := score_le_gain w s
        have hmask : positiveMask w ≠ ∅ := by
          intro hm
          have hg : gain w = 0 := by
            rw [← score_positiveMask, hm]
            simp [score]
          have he : score w s = gain w := by
            linarith
          have hsub := equality_subset w s he
          rw [hm] at hsub
          apply hs
          ext i
          constructor
          · intro hi
            exact hsub hi
          · intro hi
            simp at hi
        exact hc ⟨hmask, hge.trans hgain⟩
      simp [payoff, hs, hlt.le, ne_of_lt hlt]

omit [DecidableEq I] in
theorem mask_empty_iff (w : I → ℝ) :
    positiveMask w = ∅ ↔ ∀ i, w i < 0 := by
  constructor
  · intro h i
    by_contra! hi
    have hm : i ∈ positiveMask w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [h] at hm
    simp at hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_le.mpr (h i)) (Finset.mem_filter.mp hi).2

theorem silence_iff (w : I → ℝ) (d : ℝ) :
    choice w d = ∅ ↔
      (∀ i, w i < 0) ∨ gain w < d := by
  rw [← mask_empty_iff]
  unfold choice
  by_cases hm : positiveMask w = ∅
  · simp [hm]
  · by_cases hd : d ≤ gain w
    · simp [hm, hd, not_lt.mpr hd]
    · simp [hm, hd, lt_of_not_ge hd]

theorem disclosure_iff (w : I → ℝ) (d : ℝ) (i : I) :
    i ∈ choice w d ↔ 0 ≤ w i ∧ d ≤ gain w := by
  constructor
  · intro hi
    by_cases hc : positiveMask w ≠ ∅ ∧ d ≤ gain w
    · rw [choice, if_pos hc] at hi
      exact ⟨(Finset.mem_filter.mp hi).2, hc.2⟩
    · rw [choice, if_neg hc] at hi
      simp at hi
  · rintro ⟨hi, hd⟩
    have hmem : i ∈ positiveMask w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hc : positiveMask w ≠ ∅ ∧ d ≤ gain w :=
      ⟨Finset.ne_empty_of_mem hmem, hd⟩
    rw [choice, if_pos hc]
    exact hmem

/- Flat price minus additive costs decomposes coordinatewise. -/

def flatPrice (x p : I → ℝ) (s : Finset I) : ℝ :=
  ∑ i, if i ∈ s then x i else p i

theorem flat_decomposition (x p c : I → ℝ)
    (s : Finset I) (c₀ : ℝ) :
    flatPrice x p s -
        (c₀ + ∑ i, if i ∈ s then c i else 0) =
      (∑ i, p i) - c₀ +
        score (fun i => x i - p i - c i) s := by
  unfold flatPrice score
  have he :
      (∑ i, if i ∈ s then x i else p i) -
        (∑ i, if i ∈ s then c i else 0) =
      (∑ i, p i) +
        ∑ i, if i ∈ s then x i - p i - c i else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      ring
    · simp [hi]
  linarith

/- Independence factorization for a hidden coordinate. -/

theorem hidden_coordinate
    {U V : Type} [Fintype U] [Fintype V]
    (a : U → ℝ) (b : V → ℝ)
    (x : U → ℝ) (A : U → ℝ) (B : V → ℝ) (p : ℝ)
    (hzero : ∑ u, a u * A u * (x u - p) = 0) :
    (∑ v, ∑ u,
      (b v * B v) * (a u * A u * (x u - p))) = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [← Finset.mul_sum, hzero, mul_zero]

theorem strict_suppression
    {U : Type} [Fintype U]
    (z : U → ℝ)
    (hn : ∀ u, 0 ≤ z u)
    (hp : ∃ u, 0 < z u) :
    0 < ∑ u, z u := by
  obtain ⟨u, hu⟩ := hp
  exact Finset.sum_pos'
    (fun i _ => hn i) ⟨u, Finset.mem_univ _, hu⟩

/- Exact conditional covariance identity. -/

def firstProb (a b d s : ℝ) : ℝ :=
  a + b * d + s

def secondProb (a d e s : ℝ) : ℝ :=
  d + e * a + s

def jointProb (a b d e s : ℝ) : ℝ :=
  a * d + a * e + b * d + s

def five (a b c d e f r s : ℝ) : ℝ :=
  a * e * c + b * d * f +
  r * (a + d - a * d) + s * r +
  s * (c + f - c * f)

theorem five_identity (a b d e s : ℝ) :
    jointProb a b d e s -
      firstProb a b d s * secondProb a d e s =
    five a b (1 - a - b) d e (1 - d - e)
      (b * e - s) s := by
  unfold jointProb firstProb secondProb five
  ring

theorem union_nonneg (a d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (ha1 : a ≤ 1) :
    0 ≤ a + d - a * d := by
  have h := mul_nonneg (sub_nonneg.mpr ha1) hd
  nlinarith only [ha, h]

theorem conditional_cov_nonneg (a b d e s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : a + b ≤ 1) (hde : d + e ≤ 1)
    (hs : 0 ≤ s) (hsb : s ≤ b * e) :
    0 ≤ jointProb a b d e s -
      firstProb a b d s * secondProb a d e s := by
  rw [five_identity]
  have hc : 0 ≤ 1 - a - b := by linarith
  have hf : 0 ≤ 1 - d - e := by linarith
  have hr : 0 ≤ b * e - s := by linarith
  have hu := union_nonneg a d ha hd (by linarith)
  have hv := union_nonneg (1 - a - b) (1 - d - e)
    hc hf (by linarith)
  unfold five
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg ha he) hc)
          (mul_nonneg (mul_nonneg hb hd) hf))
        (mul_nonneg hr hu))
      (mul_nonneg hs hr))
    (mul_nonneg hs hv)

/- Scalar Harris inequality for a finite distribution. -/

variable {J : Type} [Fintype J]

def avg (w f : J → ℝ) : ℝ :=
  ∑ i, w i * f i

theorem avg_add (w f g : J → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (w f g : J → ℝ) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (w f : J → ℝ) (a : ℝ) :
    avg w (fun i => a * f i) = a * avg w f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem avg_const (w : J → ℝ)
    (hw : ∑ i, w i = 1) (a : ℝ) :
    avg w (fun _ => a) = a := by
  unfold avg
  rw [← Finset.sum_mul, hw, one_mul]

theorem avg_mono (w f g : J → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := by
  unfold avg
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

theorem scalar_harris (w f g : J → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1)
    (hord : ∀ i j, 0 ≤ (f i - f j) * (g i - g j)) :
    avg w f * avg w g ≤ avg w (fun i => f i * g i) := by
  have hpoint : ∀ i,
      g i * avg w f + f i * avg w g ≤
      f i * g i + avg w (fun j => f j * g j) := by
    intro i
    have h := avg_mono w
      (fun j => g i * f j + f i * g j)
      (fun j => f i * g i + f j * g j)
      hw (by
        intro j
        nlinarith only [hord i j])
    rw [avg_add, avg_mul, avg_mul, avg_add,
      avg_const w h1] at h
    exact h
  have h := avg_mono w
    (fun i => avg w f * g i + avg w g * f i)
    (fun i => f i * g i + avg w (fun j => f j * g j))
    hw (by
      intro i
      nlinarith only [hpoint i])
  rw [avg_add, avg_mul, avg_mul, avg_add,
    avg_const w h1] at h
  nlinarith only [h]

theorem antitone_product (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g) (x y : ℝ) :
    0 ≤ (f x - f y) * (g x - g y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg
      (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))

theorem total_covariance (w f g j : J → ℝ) :
    avg w j - avg w f * avg w g =
    avg w (fun i => j i - f i * g i) +
      (avg w (fun i => f i * g i) - avg w f * avg w g) := by
  rw [avg_sub]
  ring

theorem covariance_two_channels (w f g j : J → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1)
    (hc : ∀ i, f i * g i ≤ j i)
    (hord : ∀ i k, 0 ≤ (f i - f k) * (g i - g k)) :
    0 ≤ avg w j - avg w f * avg w g ∧
    (0 < avg w j - avg w f * avg w g ↔
      0 < avg w (fun i => j i - f i * g i) ∨
      0 < avg w (fun i => f i * g i) - avg w f * avg w g) := by
  have hI : 0 ≤ avg w (fun i => j i - f i * g i) := by
    unfold avg
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (sub_nonneg.mpr (hc i))
  have hII := scalar_harris w f g hw h1 hord
  rw [total_covariance]
  constructor
  · linarith
  · constructor
    · intro h
      by_cases hp : 0 < avg w (fun i => j i - f i * g i)
      · exact Or.inl hp
      · right
        linarith
    · rintro (h | h) <;> linarith

theorem zero_covariance_example :
    (0 : ℝ) = 0 + 0 ∧
    (1 : ℝ) / 4 - (1 / 2) * (1 / 2) = 0 ∧
    (3 : ℝ) / 2 > 1 / 2 := by
  norm_num

end T2

/- ================================================================
   T3. Verrecchia phase transition
   ================================================================ -/

namespace T3

theorem entrant_iff (base z δ : ℝ) :
    base + z < base + δ ↔ z < δ := by
  constructor <;> intro h <;> linarith

theorem silence_positive
    {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    T2.choice w δ = ∅ ↔ T2.gain w < δ := by
  rw [T2.silence_iff]
  constructor
  · rintro (h | h)
    · have hm := (T2.mask_empty_iff w).mpr h
      rw [← T2.score_positiveMask, hm]
      simpa [T2.score] using hδ
    · exact h
  · exact Or.inr

/- Centered integrals over the silence event. -/

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {K : ℕ}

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

variable (L : Law Ω K)

def W (ω : Ω) (i : Fin K) : ℝ :=
  L.x ω i - L.p - L.c

def silent (δ : ℝ) : Set Ω :=
  {ω | T2.choice (W L ω) δ = ∅}

def mass (δ : ℝ) : ℝ :=
  (∫ _ω in silent L δ, (1 : ℝ) ∂L.μ) / L.F ^ K

def numerator (δ : ℝ) : ℝ :=
  (∫ ω in silent L δ,
    (∑ i, (L.x ω i - L.p)) ∂L.μ) / L.F ^ K

def phi (δ : ℝ) : ℝ :=
  numerator L δ / mass L δ

def bundlePrice (δ : ℝ) : ℝ :=
  K * L.p + δ

def band (i : Fin K) (δ : ℝ) : ℝ :=
  ∫ _ω in {ω | 0 ≤ W L ω i ∧ W L ω i < δ},
    (1 : ℝ) ∂L.μ

theorem silent_iff_gain (ω : Ω) (δ : ℝ) (hδ : 0 < δ) :
    ω ∈ silent L δ ↔ T2.gain (W L ω) < δ := by
  exact silence_positive (W L ω) δ hδ

theorem credible_iff_fixed (δ : ℝ)
    (hm : 0 < mass L δ) :
    numerator L δ = δ * mass L δ ↔ phi L δ = δ := by
  unfold phi
  exact (div_eq_iff hm.ne').symm

/- External analytic assumptions. -/

structure Regular (i : Fin K) : Prop where
  mass_zero : mass L 0 = 1
  numerator_zero : numerator L 0 = 0
  mass_deriv : ∃ m : ℝ,
    HasDerivWithinAt (mass L) m (Set.Ioi 0) 0
  band_deriv :
    HasDerivWithinAt (band L i) L.f (Set.Ioi 0) 0
  remainder_deriv :
    HasDerivWithinAt
      (fun δ => numerator L δ -
        ((K : ℝ) * L.c / L.F) * band L i δ)
      0 (Set.Ioi 0) 0
  continuous : Continuous (phi L)
  mass_pos : ∀ δ, 0 < δ → 0 < mass L δ
  upper : ∃ B : ℝ, ∀ δ, 0 < δ → phi L δ ≤ B

theorem phi_zero (i : Fin K) (h : Regular L i) :
    phi L 0 = 0 := by
  simp [phi, h.numerator_zero]

theorem phi_deriv (i : Fin K) (h : Regular L i) :
    HasDerivWithinAt (phi L)
      ((K : ℝ) * L.c * L.f / L.F) (Set.Ioi 0) 0 := by
  obtain ⟨m, hm⟩ := h.mass_deriv
  have hn :
      HasDerivWithinAt
        (fun δ =>
          (numerator L δ -
            ((K : ℝ) * L.c / L.F) * band L i δ) +
          ((K : ℝ) * L.c / L.F) * band L i δ)
        (0 + ((K : ℝ) * L.c / L.F) * L.f)
        (Set.Ioi 0) 0 :=
    h.remainder_deriv.add
      (h.band_deriv.const_mul ((K : ℝ) * L.c / L.F))
  have hn' : HasDerivWithinAt (numerator L)
      (0 + ((K : ℝ) * L.c / L.F) * L.f)
      (Set.Ioi 0) 0 := by
    simpa only [sub_add_cancel] using hn
  have hm0 : mass L 0 ≠ 0 := by
    rw [h.mass_zero]
    norm_num
  have hd := hn'.div hm hm0
  rw [h.mass_zero, h.numerator_zero] at hd
  unfold phi
  convert hd using 1
  ring

/- Generic IVT certificate with strict endpoint signs. -/

theorem strict_root {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hc : Continuous f)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f x = 0 := by
  obtain ⟨x, hx, hz⟩ :=
    intermediate_value_Icc hab.le hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from
        ⟨ha.le, hb.le⟩)
  refine ⟨x, ?_, ?_, hz⟩
  · apply lt_of_le_of_ne hx.1
    intro he
    subst x
    linarith
  · apply lt_of_le_of_ne hx.2
    intro he
    subst x
    linarith

theorem positive_fixed_point {f : ℝ → ℝ} {d : ℝ}
    (h0 : f 0 = 0)
    (hd : HasDerivWithinAt f d (Set.Ioi 0) 0)
    (hd1 : 1 < d)
    (hc : Continuous f)
    (hu : ∃ B : ℝ, ∀ x, 0 < x → f x ≤ B) :
    ∃ x : ℝ, 0 < x ∧ f x = x := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨And.left, fun h => ⟨h, ne_of_gt h⟩⟩
  rw [hset] at hd
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
    self_mem_nhdsWithin
  have hslope : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 < slope f 0 x :=
    hd.eventually
      (show ∀ᶠ y in 𝓝 d, 1 < y from Ioi_mem_nhds hd1)
  obtain ⟨a, ha, hfa⟩ := (hpos.and hslope).exists
  rw [slope_def_field, h0, sub_zero, sub_zero,
    lt_div_iff₀ ha, one_mul] at hfa
  obtain ⟨B, hB⟩ := hu
  let b : ℝ := max a B + 1
  have hab : a < b := by
    unfold b
    linarith [le_max_left a B]
  have hb : B < b := by
    unfold b
    linarith [le_max_right a B]
  have hfb := hB b (by linarith)
  obtain ⟨x, hax, _, hx⟩ :=
    strict_root (f := fun t => t - f t)
      hab (continuous_id.sub hc)
      (sub_neg.mpr hfa)
      (sub_pos.mpr (lt_of_le_of_lt hfb hb))
  change x - f x = 0 at hx
  exact ⟨x, ha.trans hax, (sub_eq_zero.mp hx).symm⟩

theorem phase_transition (i : Fin K)
    (h : Regular L i)
    (hs : 1 < (K : ℝ) * L.c * L.f / L.F) :
    ∃ δ : ℝ, 0 < δ ∧
      numerator L δ = δ * mass L δ ∧
      (K : ℝ) * L.p < bundlePrice L δ := by
  obtain ⟨δ, hd, he⟩ :=
    positive_fixed_point (phi_zero L i h)
      (phi_deriv L i h) hs h.continuous h.upper
  refine ⟨δ, hd,
    (credible_iff_fixed L δ (h.mass_pos δ hd)).mpr he, ?_⟩
  unfold bundlePrice
  linarith

/- Closed-form one-dimensional gamma calculations. -/

theorem gamma_uniform (c b : ℝ)
    (hc : 0 < c) (hb : 2 * c < b) :
    c * (1 / b) / (2 * c / b) = 1 / 2 := by
  have hb0 : 0 < b := by linarith
  have hd : 0 < 2 * c / b := by positivity
  apply (div_eq_iff hd.ne').mpr
  ring

theorem gamma_linear (c b : ℝ)
    (hc : 0 < c) (hb : 3 * c < b) :
    c * (2 * (3 * c) / b ^ 2) /
      ((3 * c) ^ 2 / b ^ 2) = 2 / 3 := by
  have hb0 : 0 < b := by linarith
  have hd : 0 < (3 * c) ^ 2 / b ^ 2 := by positivity
  apply (div_eq_iff hd.ne').mpr
  ring

theorem uniform_threshold (k : ℕ) :
    1 < (k : ℝ) * (1 / 2) ↔ 3 ≤ k := by
  constructor
  · intro h
    have h' : (2 : ℝ) < k := by linarith
    have hn : 2 < k := by exact_mod_cast h'
    omega
  · intro h
    have h' : (3 : ℝ) ≤ k := by exact_mod_cast h
    linarith

theorem linear_threshold :
    (1 : ℝ) < 2 * (2 / 3) := by
  norm_num

/- Normalized shell moments in the untruncated region. -/

def MU2 (t : ℝ) : ℝ :=
  1 + 2 * t + t ^ 2 / 2

def NU2 (t : ℝ) : ℝ :=
  2 * (t / 2 + t ^ 2 / 2) +
  (t ^ 2 / 2 + t ^ 3 / 3)

def MU3 (t : ℝ) : ℝ :=
  1 + 3 * t + 3 * t ^ 2 / 2 + t ^ 3 / 6

def NU3 (t : ℝ) : ℝ :=
  3 * (t / 2 + t ^ 2 / 2) +
  3 * (t ^ 2 / 2 + t ^ 3 / 3) +
  (t ^ 3 / 4 + t ^ 4 / 8)

def oneMass (t : ℝ) : ℝ :=
  2 * t + t ^ 2

def oneMoment (t : ℝ) : ℝ :=
  t ^ 2 + 2 * t ^ 3 / 3

def twoMass (t : ℝ) : ℝ :=
  2 * t ^ 2 + 4 * t ^ 3 / 3 + t ^ 4 / 6

def twoMoment (t : ℝ) : ℝ :=
  4 * t ^ 3 / 3 + t ^ 4 + 2 * t ^ 5 / 15

def ML2 (t : ℝ) : ℝ :=
  1 + 2 * oneMass t + twoMass t

def NL2 (t : ℝ) : ℝ :=
  2 * (oneMass t / 3 + oneMoment t) +
  2 * twoMass t / 3 + twoMoment t

def PU3 (t : ℝ) : ℝ :=
  t ^ 3 + 6 * t ^ 2 - 12

def PL2 (t : ℝ) : ℝ :=
  3 * t ^ 4 + 20 * t ^ 3 + 40 * t ^ 2 - 30

theorem uniform_two_residual (t : ℝ) :
    NU2 t - t * MU2 t =
      -(t ^ 2 / 2) - t ^ 3 / 6 := by
  unfold NU2 MU2
  ring

theorem uniform_three_residual (t : ℝ) :
    NU3 t - t * MU3 t = -t * PU3 t / 24 := by
  unfold NU3 MU3 PU3
  ring

theorem linear_two_residual (t : ℝ) :
    NL2 t - t * ML2 t = -t * PL2 t / 90 := by
  unfold NL2 ML2 oneMass oneMoment twoMass twoMoment PL2
  ring

theorem uniform_two_negative (t : ℝ) (ht : 0 < t) :
    NU2 t < t * MU2 t := by
  have h2 : 0 < t ^ 2 := by positivity
  have h3 : 0 < t ^ 3 := by positivity
  linarith [uniform_two_residual t]

theorem uniform_three_bracket :
    ∃ t : ℝ, 32 / 25 < t ∧ t < 129 / 100 ∧ PU3 t = 0 := by
  apply strict_root
  · norm_num
  · unfold PU3
    fun_prop
  · norm_num [PU3]
  · norm_num [PU3]

theorem linear_two_bracket :
    ∃ t : ℝ, 73 / 100 < t ∧ t < 731 / 1000 ∧ PL2 t = 0 := by
  apply strict_root
  · norm_num
  · unfold PL2
    fun_prop
  · norm_num [PL2]
  · norm_num [PL2]

theorem PU3_strict (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    PU3 x < PU3 y := by
  have hy : 0 < y := by linarith
  have h :
      PU3 y - PU3 x =
        (y - x) * (y ^ 2 + y * x + x ^ 2 + 6 * (y + x)) := by
    unfold PU3
    ring
  have hp : 0 < y - x := by linarith
  have hq : 0 < y ^ 2 + y * x + x ^ 2 + 6 * (y + x) := by
    positivity
  linarith [mul_pos hp hq]

theorem PL2_strict (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    PL2 x < PL2 y := by
  have hy : 0 < y := by linarith
  have h :
      PL2 y - PL2 x =
      (y - x) *
        (3 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
         20 * (y ^ 2 + y * x + x ^ 2) + 40 * (y + x)) := by
    unfold PL2
    ring
  have hp : 0 < y - x := by linarith
  have hq : 0 <
      3 * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
      20 * (y ^ 2 + y * x + x ^ 2) + 40 * (y + x) := by
    positivity
  linarith [mul_pos hp hq]

theorem unique_positive_root (f : ℝ → ℝ)
    (hm : ∀ x y, 0 < x → x < y → f x < f y)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hfx : f x = 0) (hfy : f y = 0) :
    x = y := by
  rcases lt_trichotomy x y with h | h | h
  · linarith [hm x y hx h]
  · exact h
  · linarith [hm y x hy h]

theorem rescaling_uniform (t : ℝ) :
    (2 * t) ^ 3 + 12 * (2 * t) ^ 2 - 96 =
      8 * PU3 t := by
  unfold PU3
  ring

theorem rescaling_linear (t : ℝ) :
    (3 * t) ^ 4 + 20 * (3 * t) ^ 3 +
      120 * (3 * t) ^ 2 - 810 = 27 * PL2 t := by
  unfold PL2
  ring

/- Explicit external integral-to-shell bridge. -/

structure ShellBridge (M N : ℝ → ℝ) (τ cap : ℝ) : Prop where
  tau_pos : 0 < τ
  cap_pos : 0 < cap
  mass_formula : ∀ t, 0 < t → t ≤ cap →
    mass L (τ * t) = M t
  numerator_formula : ∀ t, 0 < t → t ≤ cap →
    numerator L (τ * t) = τ * N t

theorem shell_fixed
    {M N : ℝ → ℝ} {τ cap t : ℝ}
    (h : ShellBridge L M N τ cap)
    (ht : 0 < t) (hcap : t ≤ cap)
    (hm : 0 < M t) (he : N t = t * M t) :
    phi L (τ * t) = τ * t := by
  unfold phi
  rw [h.mass_formula t ht hcap,
    h.numerator_formula t ht hcap, he]
  apply (div_eq_iff hm.ne').mpr
  ring

theorem uniform_three_fixed
    (L3 : Law Ω 3) {τ cap : ℝ}
    (h : ShellBridge L3 MU3 NU3 τ cap)
    (hc : 129 / 100 ≤ cap) :
    ∃ t : ℝ, 32 / 25 < t ∧ t < 129 / 100 ∧
      phi L3 (τ * t) = τ * t := by
  obtain ⟨t, ht, hu, he⟩ := uniform_three_bracket
  have hp : 0 < t := by linarith
  refine ⟨t, ht, hu, shell_fixed L3 h hp (by linarith) ?_ ?_⟩
  · unfold MU3
    positivity
  · have hr := uniform_three_residual t
    rw [he] at hr
    linarith

theorem linear_two_fixed
    (L2 : Law Ω 2) {τ cap : ℝ}
    (h : ShellBridge L2 ML2 NL2 τ cap)
    (hc : 731 / 1000 ≤ cap) :
    ∃ t : ℝ, 73 / 100 < t ∧ t < 731 / 1000 ∧
      phi L2 (τ * t) = τ * t := by
  obtain ⟨t, ht, hu, he⟩ := linear_two_bracket
  have hp : 0 < t := by linarith
  refine ⟨t, ht, hu, shell_fixed L2 h hp (by linarith) ?_ ?_⟩
  · unfold ML2 oneMass twoMass
    positivity
  · have hr := linear_two_residual t
    rw [he] at hr
    linarith

theorem uniform_two_global
    (L2 : Law Ω 2) {τ cap : ℝ}
    (h : ShellBridge L2 MU2 NU2 τ cap)
    (hupper : ∀ t, cap < t → phi L2 (τ * t) ≤ τ * cap)
    (t : ℝ) (ht : 0 < t) :
    phi L2 (τ * t) < τ * t := by
  by_cases hc : t ≤ cap
  · unfold phi
    rw [h.mass_formula t ht hc, h.numerator_formula t ht hc]
    have hm : 0 < MU2 t := by
      unfold MU2
      positivity
    apply (div_lt_iff₀ hm).mpr
    have hp := mul_lt_mul_of_pos_left
      (uniform_two_negative t ht) h.tau_pos
    simpa only [mul_assoc] using hp
  · have hlt : cap < t := lt_of_not_ge hc
    exact lt_of_le_of_lt (hupper t hlt)
      (mul_lt_mul_of_pos_left hlt h.tau_pos)

end T3

/- ================================================================
   T4. Carbon-A and Carbon-0
   Exact response lengths for uniform first-coordinate cost
   ================================================================ -/

namespace T4

def p : ℝ :=
  (39 + Real.sqrt 3641) / 10

def b : ℝ := 171 / 25

def target : ℝ := 137 / 20

theorem p_equation :
    5 * p ^ 2 - 39 * p - 106 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3641 by norm_num)
  unfold p
  nlinarith only [hs]

theorem p_bounds :
    9934 / 1000 < p ∧ p < 99345 / 10000 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3641 by norm_num)
  have hn := Real.sqrt_nonneg (3641 : ℝ)
  have hl : 60.34 < Real.sqrt (3641 : ℝ) := by
    by_contra! h
    have hm := mul_self_le_mul_self hn h
    nlinarith only [hs, hm]
  have hu : Real.sqrt (3641 : ℝ) < 60.345 := by
    by_contra! h
    have hm := mul_self_le_mul_self
      (show (0 : ℝ) ≤ 60.345 by norm_num) h
    nlinarith only [hs, hm]
  unfold p
  constructor <;> linarith

/- Low value a and prior probability w of the high value. -/

def Carbon (a w : ℝ) : Prop :=
  (a = 1 ∧ w = 13 / 20) ∨
  (a = 0 ∧ w = 137 / 200)

theorem carbon_parameters (a w : ℝ) (h : Carbon a w) :
    0 ≤ a ∧ a ≤ 1 ∧ 0 < w ∧ w < 1 ∧
    (1 - w) * a + w * 10 = target ∧
    a < b ∧ b < target := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [b, target]

def lowCost (a : ℝ) : ℝ :=
  if a = 0 then 0 else 79 / 25

theorem second_coordinate (a w : ℝ) (h : Carbon a w) :
    max a (a - lowCost a) = a ∧
    max a (10 - 79 / 25) = b ∧
    max target (a - lowCost a) = target ∧
    max target (10 - 79 / 25) = target := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [lowCost, b, target, max_def]

/- Uniform cost on [1/5, 36/5]. -/

def lengthBelow (t : ℝ) : ℝ :=
  min 7 (max 0 (t - 1 / 5))

theorem length_bounds (t : ℝ) :
    0 ≤ lengthBelow t ∧ lengthBelow t ≤ 7 := by
  unfold lengthBelow
  exact ⟨le_min (by norm_num) (le_max_left _ _),
    min_le_left _ _⟩

theorem length_mono {x y : ℝ} (h : x ≤ y) :
    lengthBelow x ≤ lengthBelow y := by
  unfold lengthBelow
  exact min_le_min le_rfl
    (max_le_max le_rfl (sub_le_sub h le_rfl))

/- Common normalization 1/14 is suppressed. -/

def H (z : ℝ) : ℝ :=
  min 7 (z - 19 / 5)

def M (z : ℝ) : ℝ :=
  if p < z then 7 + H z else 0

def N (z : ℝ) : ℝ :=
  if p < z then 63 + 11 * H z else 0

theorem first_lengths (z : ℝ) (hz : p < z) :
    lengthBelow (36 / 5 - (9 - z) + 1 / 5) = 7 ∧
    lengthBelow (36 / 5 - (11 - z) + 1 / 5) = H z := by
  obtain ⟨hp, _⟩ := p_bounds
  constructor
  · unfold lengthBelow
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    linarith
  · unfold lengthBelow H
    have he : 36 / 5 - (11 - z) + 1 / 5 - 1 / 5 =
        z - 19 / 5 := by ring
    rw [he, max_eq_right (by linarith : 0 ≤ z - 19 / 5)]

theorem first_nonnegative (z : ℝ) :
    0 ≤ M z := by
  by_cases hz : p < z
  · rw [M, if_pos hz]
    obtain ⟨hp, _⟩ := p_bounds
    have hh : 0 ≤ H z := by
      unfold H
      apply le_min <;> linarith
    linarith
  · simp [M, hz]

theorem first_upper (z : ℝ) :
    N z ≤ 10 * M z := by
  by_cases hz : p < z
  · simp only [M, N, if_pos hz]
    have hh : H z ≤ 7 := min_le_left _ _
    linarith
  · simp [M, N, hz]

theorem first_zeros (z : ℝ) (hz : z ≤ p) :
    M z = 0 ∧ N z = 0 := by
  simp [M, N, not_lt.mpr hz]

theorem first_full (z : ℝ) (hz : 54 / 5 ≤ z) :
    M z = 14 ∧ N z = 140 := by
  obtain ⟨_, hp⟩ := p_bounds
  have h : p < z := by linarith
  have he : H z = 7 := by
    unfold H
    apply min_eq_left
    linarith
  norm_num [M, N, h, he]

theorem first_bayes :
    63 + 11 * (p - 19 / 5) =
      p * (7 + (p - 19 / 5)) := by
  nlinarith only [p_equation]

theorem first_safe (z : ℝ) (hm : 0 < M z) :
    N z < z * M z := by
  obtain ⟨hp, _⟩ := p_bounds
  by_cases hz : p < z
  · by_cases hh : z - 19 / 5 ≤ 7
    · have he : H z = z - 19 / 5 := min_eq_right hh
      simp only [M, N, if_pos hz, he]
      have hprod : 0 < (z - p) * (z + p - 39 / 5) :=
        mul_pos (by linarith) (by linarith)
      nlinarith only [hprod, p_equation]
    · have hf := first_full z (by linarith)
      rw [hf.1, hf.2]
      linarith
  · have hzero := first_zeros z (le_of_not_gt hz)
    linarith [hzero.1]

/- The mixture certificate covers two response geometries. -/

theorem mixture_safe (a w q l h : ℝ)
    (hc : Carbon a w)
    (hl : 0 < l) (hh : 0 ≤ h) (ho : h ≤ l)
    (thin : q ≤ target →
      (677 / 100 < q ∧ 14 ≤ l ∧ h ≤ 133 / 10) ∨
      (171 / 25 < q ∧ 4 ≤ l ∧ h ≤ 1)) :
    (1 - w) * (a * l) + w * (10 * h) <
      q * ((1 - w) * l + w * h) := by
  by_cases hq : q ≤ target
  · rcases thin hq with ⟨hq0, hl0, hh0⟩ |
      ⟨hq0, hl0, hh0⟩
    · have h1 := mul_nonneg
        (sub_nonneg.mpr hq0.le) hl.le
      have h2 := mul_nonneg
        (sub_nonneg.mpr hq0.le) hh
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        nlinarith only [h1, h2, hl0, hh0]
    · have h1 := mul_nonneg
        (sub_nonneg.mpr hq0.le) hl.le
      have h2 := mul_nonneg
        (sub_nonneg.mpr hq0.le) hh
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        nlinarith only [h1, h2, hl0, hh0]
  · have hqt : target < q := lt_of_not_ge hq
    unfold target at hqt
    have h1 := mul_pos (sub_pos.mpr hqt) hl
    have h2 := mul_nonneg (sub_nonneg.mpr hqt.le) hh
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      nlinarith only [h1, h2, ho]

/- Silence channel. -/

def silenceMass (a w Q : ℝ) : ℝ :=
  (1 - w) * M (Q - a) + w * M (Q - b)

def silenceNumerator (a w Q : ℝ) : ℝ :=
  (1 - w) * (N (Q - a) + a * M (Q - a)) +
    w * (N (Q - b) + 10 * M (Q - b))

theorem silence_safe (a w Q : ℝ)
    (hc : Carbon a w)
    (hm : 0 < silenceMass a w Q) :
    silenceNumerator a w Q < Q * silenceMass a w Q := by
  obtain ⟨_, ha1, hw, hw1, _, _, _⟩ :=
    carbon_parameters a w hc
  have hw0 : 0 < 1 - w := by linarith
  obtain ⟨hp, _⟩ := p_bounds
  unfold silenceMass at hm ⊢
  unfold silenceNumerator
  by_cases hz : p < Q - b
  · have hfull := first_full (Q - a) (by
      unfold b at hz
      linarith)
    have hl : 0 < M (Q - a) := by
      rw [hfull.1]
      norm_num
    have hh := first_nonnegative (Q - b)
    have hh14 : M (Q - b) ≤ 14 := by
      rw [M, if_pos hz]
      have he : H (Q - b) ≤ 7 := min_le_left _ _
      linarith
    have ho : M (Q - b) ≤ M (Q - a) := by
      rw [hfull.1]
      exact hh14
    have hmix := mixture_safe a w (Q - 10)
      (M (Q - a)) (M (Q - b)) hc hl hh ho (by
        intro hq
        left
        refine ⟨?_, hfull.1.ge, ?_⟩
        · unfold b at hz
          linarith
        · rw [M, if_pos hz]
          have he : H (Q - b) ≤ Q - b - 19 / 5 :=
            min_le_right _ _
          have hb : b = 171 / 25 := rfl
          have ht : target = 137 / 20 := rfl
          linarith only [he, hb, ht, hq])
    have hlow := mul_le_mul_of_nonneg_left
      (first_upper (Q - a)) hw0.le
    have hhigh := mul_le_mul_of_nonneg_left
      (first_upper (Q - b)) hw.le
    nlinarith only [hmix, hlow, hhigh]
  · obtain ⟨hmh, hnh⟩ :=
      first_zeros (Q - b) (le_of_not_gt hz)
    rw [hmh, hnh]
    rw [hmh] at hm
    have hl : 0 < M (Q - a) := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos hw0.le h
      linarith
    have hs := mul_lt_mul_of_pos_left
      (first_safe (Q - a) hl) hw0
    nlinarith only [hs]

/- Channel disclosing coordinate 1.
   q is the offered residual price Q - x1. -/

def hits (x u q : ℝ) : ℝ :=
  if u < q then lengthBelow (q - u + x - p) else 0

theorem hits_nonneg (x u q : ℝ) :
    0 ≤ hits x u q := by
  unfold hits
  split
  · exact (length_bounds _).1
  · exact le_rfl

theorem hits_order (x a q : ℝ) (ha : a ≤ b) :
    hits x b q ≤ hits x a q := by
  by_cases h : b < q
  · have h' : a < q := by linarith
    simp only [hits, if_pos h, if_pos h']
    apply length_mono
    linarith
  · rw [hits, if_neg h]
    exact hits_nonneg x a q

def partialMass (a w x q : ℝ) : ℝ :=
  (1 - w) * hits x a q + w * hits x b q

def partialNumerator (a w x q : ℝ) : ℝ :=
  (1 - w) * (a * hits x a q) + w * (10 * hits x b q)

theorem partial_one_safe (a w x q : ℝ)
    (hc : Carbon a w)
    (hx : x = 9 ∨ x = 11)
    (hm : 0 < partialMass a w x q) :
    partialNumerator a w x q < q * partialMass a w x q := by
  obtain ⟨_, ha1, hw, hw1, _, hab, _⟩ :=
    carbon_parameters a w hc
  obtain ⟨hp0, hp1⟩ := p_bounds
  have hx0 : 9 ≤ x := by
    rcases hx with rfl | rfl <;> norm_num
  have hx1 : x ≤ 11 := by
    rcases hx with rfl | rfl <;> norm_num
  have ho := hits_order x a q hab.le
  have hh := hits_nonneg x b q
  have hw0 : 0 < 1 - w := by linarith
  unfold partialMass at hm ⊢
  unfold partialNumerator
  have hl : 0 < hits x a q := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hw0.le h
    have h2 := mul_nonpos_of_nonneg_of_nonpos hw.le
      (ho.trans h)
    linarith
  by_cases hbq : b < q
  · have haq : a < q := by linarith
    apply mixture_safe a w q (hits x a q) (hits x b q)
      hc hl hh ho
    intro hq
    right
    refine ⟨hbq, ?_, ?_⟩
    · rw [hits, if_pos haq]
      unfold lengthBelow
      apply le_min
      · norm_num
      · apply le_trans _ (le_max_right _ _)
        unfold b at hbq
        linarith
    · rw [hits, if_pos hbq]
      unfold lengthBelow
      apply le_trans (min_le_right _ _)
      apply max_le
      · norm_num
      · unfold b
        unfold target at hq
        linarith
  · have hzero : hits x b q = 0 := by
      simp [hits, hbq]
    have haq : a < q := by
      by_contra h
      simp [hits, h] at hl
    rw [hzero]
    have hp := mul_pos hw0 hl
    have hs := mul_pos (sub_pos.mpr haq) hp
    nlinarith only [hs]

/- Channel disclosing coordinate 2. -/

theorem partial_two_safe (q r : ℝ)
    (hr : 0 ≤ r) (hm : 0 < M (q - r)) :
    N (q - r) < q * M (q - r) := by
  have hs := first_safe (q - r) hm
  have hp := mul_nonneg hr hm.le
  nlinarith only [hs, hp]

theorem disclosed_slack (x c price : ℝ) :
    0 ≤ max price (x - c) + c - x := by
  linarith [le_max_right price (x - c)]

theorem full_safe (x y c d U Q : ℝ)
    (hopt : x + y - (c + d) ≤ U)
    (hentry : U < Q - (c + d)) :
    x + y < Q := by
  linarith

/- Conditional-price inequalities with positive mass. -/

theorem conditional_safe (m n Q : ℝ)
    (hm : 0 < m) (h : n < Q * m) :
    n / m - Q < 0 := by
  have he := (div_lt_iff₀ hm).mpr h
  linarith

theorem carbon_A_silence (Q : ℝ)
    (hm : 0 < silenceMass 1 (13 / 20) Q) :
    silenceNumerator 1 (13 / 20) Q /
      silenceMass 1 (13 / 20) Q - Q < 0 := by
  exact conditional_safe _ _ _ hm
    (silence_safe _ _ _ (Or.inl ⟨rfl, rfl⟩) hm)

theorem carbon_zero_silence (Q : ℝ)
    (hm : 0 < silenceMass 0 (137 / 200) Q) :
    silenceNumerator 0 (137 / 200) Q /
      silenceMass 0 (137 / 200) Q - Q < 0 := by
  exact conditional_safe _ _ _ hm
    (silence_safe _ _ _ (Or.inr ⟨rfl, rfl⟩) hm)

/- Carbon-0, x1 = 11.
   Arbitrarily small positive Q - 11 gives gap -epsilon. -/

theorem no_uniform_gap (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℝ, 0 < partialMass 0 (137 / 200) 11 q ∧
      -ε < partialNumerator 0 (137 / 200) 11 q /
        partialMass 0 (137 / 200) 11 q - q ∧
      partialNumerator 0 (137 / 200) 11 q /
        partialMass 0 (137 / 200) 11 q - q < 0 := by
  let q : ℝ := min (ε / 2) (1 / 2)
  have hq : 0 < q := lt_min (by linarith) (by norm_num)
  have hqe : q < ε :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hqb : q < b := by
    have hu : q ≤ 1 / 2 := min_le_right _ _
    unfold b
    linarith
  have hz : hits 11 b q = 0 := by
    simp [hits, not_lt.mpr hqb.le]
  have hl : 0 < hits 11 0 q := by
    rw [hits, if_pos hq]
    unfold lengthBelow
    apply lt_min
    · norm_num
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      linarith [p_bounds.2]
  have hm : 0 < partialMass 0 (137 / 200) 11 q := by
    unfold partialMass
    rw [hz]
    linarith
  have hn : partialNumerator 0 (137 / 200) 11 q = 0 := by
    unfold partialNumerator
    rw [hz]
    ring
  refine ⟨q, hm, ?_, ?_⟩ <;>
    rw [hn, zero_div] <;> linarith

/- Astra's alternative second-coordinate law.
   The first three layers have weights 1, 1, 18. -/

theorem astra_counterexample :
    ((1 : ℝ) * 0 + 1 * 2 + 18 * (15 / 2)) /
        (1 + 1 + 18) = target ∧
    (54 : ℝ) / 5 + (15 / 2 - 3 / 2) < 337 / 20 ∧
    (337 : ℝ) / 20 < p + (21 / 2 - 3 / 2) ∧
    (10 : ℝ) + target = 337 / 20 := by
  refine ⟨by norm_num [target], by norm_num, ?_,
    by norm_num [target]⟩
  linarith [p_bounds.1]

end T4

/- ================================================================
   T5. Menu neologisms and equality of participant pools
   ================================================================ -/

namespace T5

variable {S Θ : Type}

def Optimal (P C : S → ℝ) (s : S) : Prop :=
  ∀ t, P t - C t ≤ P s - C s

def Improves (A B : S → ℝ) (s : S) : Prop :=
  A s < B s

theorem forward (A B C : S → ℝ) (a b : S)
    (ha : Optimal A C a)
    (hgain : A a - C a < B b - C b) :
    Improves A B b := by
  unfold Improves
  linarith [ha b]

/- The weaker tie contract excludes ties between
   improved and unchanged messages. -/

def NoBoundaryTie (A B C : S → ℝ) (b : S) : Prop :=
  ∀ s, B s - C s = B b - C b →
    Improves A B b → Improves A B s

theorem reverse (A B C : S → ℝ) (a b : S)
    (hdom : ∀ s, A s ≤ B s)
    (hb : Optimal B C b)
    (hnt : NoBoundaryTie A B C b)
    (himp : Improves A B b) :
    A a - C a < B b - C b := by
  by_contra! h
  have he : B a - C a = B b - C b := by
    linarith [hdom a, hb a]
  have hi := hnt a he himp
  unfold Improves at hi
  linarith

theorem participation_iff (A B C : S → ℝ) (a b : S)
    (hdom : ∀ s, A s ≤ B s)
    (ha : Optimal A C a)
    (hb : Optimal B C b)
    (hnt : NoBoundaryTie A B C b) :
    A a - C a < B b - C b ↔ Improves A B b := by
  exact ⟨forward A B C a b ha,
    reverse A B C a b hdom hb hnt⟩

theorem unique_implies_no_boundary (A B C : S → ℝ) (b : S)
    (hu : ∀ s, B s - C s = B b - C b → s = b) :
    NoBoundaryTie A B C b := by
  intro s he hi
  rw [hu s he]
  exact hi

def Pool (σ : Θ → S) (s : S) : Set Θ :=
  {t | σ t = s}

def StrictPool (A B : S → ℝ) (C : Θ → S → ℝ)
    (a b : Θ → S) (s : S) : Set Θ :=
  {t | b t = s ∧ A (a t) - C t (a t) <
    B (b t) - C t (b t)}

theorem pool_equality
    (A B : S → ℝ) (C : Θ → S → ℝ)
    (a b : Θ → S)
    (hdom : ∀ s, A s ≤ B s)
    (ha : ∀ t, Optimal A (C t) (a t))
    (hb : ∀ t, Optimal B (C t) (b t))
    (hnt : ∀ t, NoBoundaryTie A B (C t) (b t))
    (s : S) (hs : Improves A B s) :
    StrictPool A B C a b s = Pool b s := by
  ext t
  constructor
  · intro h
    exact h.1
  · intro h
    have he : b t = s := h
    refine ⟨he, ?_⟩
    apply (participation_iff A B (C t) (a t) (b t)
      hdom (ha t) (hb t) (hnt t)).mpr
    rw [he]
    exact hs

/- Equality of pools transports any price functional. -/

theorem menu_bayes
    (A B : S → ℝ) (C : Θ → S → ℝ)
    (a b : Θ → S)
    (mean : Set Θ → ℝ)
    (hdom : ∀ s, A s ≤ B s)
    (ha : ∀ t, Optimal A (C t) (a t))
    (hb : ∀ t, Optimal B (C t) (b t))
    (hnt : ∀ t, NoBoundaryTie A B (C t) (b t))
    (s : S) (hs : Improves A B s)
    (hprice : mean (Pool b s) = B s) :
    mean (StrictPool A B C a b s) = B s := by
  rw [pool_equality A B C a b hdom ha hb hnt s hs]
  exact hprice

/- Explicit tie counterexample. -/

def tieA (s : Fin 3) : ℝ :=
  if s = 2 then -1 else -2

def tieB (s : Fin 3) : ℝ :=
  if s = 0 then -2 else -1

theorem tie_counterexample :
    (∀ s, tieA s ≤ tieB s) ∧
    Optimal tieA (fun _ => 0) 2 ∧
    Optimal tieB (fun _ => 0) 1 ∧
    Improves tieA tieB 1 ∧
    ¬ (tieA 2 < tieB 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    fin_cases s <;> norm_num [tieA, tieB]
  · intro s
    fin_cases s <;> norm_num [tieA]
  · intro s
    fin_cases s <;> norm_num [tieB]
  · norm_num [Improves, tieA, tieB]
  · norm_num [tieA, tieB]

theorem tie_price_failure :
    ((2 : ℝ) + 4) / 2 = 3 ∧ (2 : ℝ) < 3 := by
  norm_num

/- Carbon menu specialization. -/

theorem carbon_menu (a w u : ℝ)
    (hc : T4.Carbon a w)
    (hu : u = a ∨ u = T4.b) :
    1 / 100 ≤ T4.target - u ∧
    (1 - w) * a + w * 10 = T4.target := by
  obtain ⟨_, ha, _, _, he, _, _⟩ :=
    T4.carbon_parameters a w hc
  refine ⟨?_, he⟩
  rcases hu with hu | hu
  · rw [hu]
    unfold T4.target
    linarith
  · rw [hu]
    norm_num [T4.b, T4.target]

theorem carbon_menu_pool (a w m : ℝ)
    (hc : T4.Carbon a w)
    (hm : 0 < m) :
    (m * (1 - w) * a + m * w * 10) /
      (m * (1 - w) + m * w) = T4.target := by
  obtain ⟨_, _, _, _, he, _, _⟩ :=
    T4.carbon_parameters a w hc
  have hd : m * (1 - w) + m * w = m := by ring
  rw [hd]
  apply (div_eq_iff hm.ne').mpr
  rw [← he]
  ring

end T5

end MultiattrDisclosure.Core
