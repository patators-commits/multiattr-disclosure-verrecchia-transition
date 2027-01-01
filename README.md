# Multi-Attribute Verifiable Disclosure on $2^{[K]}$: Unconditional Verrecchia Origin-Slope Phase Transitions and Single-Game Menu-Neologism Resolution

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry` in `Solution` and proof modules, `0 native_decide`) formalization of multi-attribute costly verifiable disclosure on $2^{[K]}$, adapting the standalone preprint [`doi:10.5281/zenodo.25430045`](https://doi.org/10.5281/zenodo.25430045) (which expands and refines the multi-attribute disclosure, Farrell neologism, and menu-equilibrium framework introduced in Chapter 4 of [`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`MultiattrDisclosure.verrecchia_ftc_phase_transition_and_three_concrete_laws`** — For **every** valid differentiable i.i.d. law `IsValidIID L` and **every** dimension $n$, proves `SilencePrefers L n x (n L.p + δ) ↔ excessSum L n x ≤ δ` for $\delta \ge 0$, algebraic agreement `phi L n δ = physPhi L n δ` on $\delta \le B - \tau$ (carrying its physical Bayesian conditional-mean interpretation on $0 \le \delta \le B - \tau$, while for $\delta < 0$ the silence pool is empty and the equality holds for the signed interval-integral extensions of both formulas), **unconditional origin derivative `HasDerivAt (phi L n) (gamma L n) 0` and `HasDerivAt (physPhi L n) (gamma L n) 0`**, strict terminal contraction `physPhi L n (n(B - p)) < n(B - p)` for $1 \le n$, and unconditional existence of an interior Bayesian silence equilibrium `IsSilenceEquilibrium` whenever $1 \le n$ and $\gamma(L, n) > 1$, together with concrete `[0, 10]` FTC evaluations: `U` at $K = 2$ ($\gamma = 1$, where `Unravels U 2` means the strict inequality `phi U 2 δ < δ` on $0 < \delta \le 6$ excluding positive silence-premium fixed points, while the zero-premium equilibrium at price $4$ still retains a silence pool of probability $4/25$), `U` at $K = 3$ ($\gamma = 3/2$, unique interior root `PU3 r = 0`), and `linearLaw` at $K = 2$ ($\gamma = 4/3$, unique interior root `PL2 r = 0`).
2. **`MultiattrDisclosure.unified_carbon_game_farrell_failure_and_menu_equilibrium`** — Within **one shared 4-mask verifiable disclosure game** `carbonGame4 a c₂` ($0 \le a \le 1$, $63/20 < c_2 < 199/60$), proves that `(carbonBaseStrat4, carbonBasePrice4 a)` is a strict PBE (`IsStrictPBE4`, enforcing strictly positive prior weights) actively using all four masks, proves that **every** single-message Farrell neologism across all four masks fails credibility relative to that baseline equilibrium, and proves that the 2-item menu `(carbonMenuStrat4, carbonMenuPrice4)` on `{maskEmpty, maskAttr1}` in the **exact same game** forms a strict PBE that strictly increases **every** sender type's payoff and ex-ante sender welfare, paired with general finite-type `MenuStability` (under pointwise weak posted-value improvement `A ≤ B`, optimal baseline choices, `IsBayesianMenuEquilibrium`, and `NoBoundaryTie` for improved items with nonempty pools; its physical Bayesian posterior interpretation applies when `w` gives nonnegative prior weights with positive total weight on the nonempty pools whose posterior means are used).

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
