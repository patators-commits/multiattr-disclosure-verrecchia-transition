# Multi-Attribute Verifiable Disclosure on $2^{[K]}$: Costly Subadditive & 3-Atom Game Obstructions, FTC Verrecchia Phase Transitions, and Unified Menu-Neologism Resolution

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of multi-attribute costly verifiable disclosure on $2^{[K]}$ ([`doi:10.5281/zenodo.25430045`](https://doi.org/10.5281/zenodo.25430045)).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`MultiattrDisclosure.costly_disclosure_pbe_unraveling_subadditive_and_three_atom_games`** — Proves skeptical-floor full-unraveling equivalence `PBE G p (fun _ => univ) ↔ Marginal G p`, constructs an explicit $2^{[2]}$ mask cost `maskCost` with proved subadditivity (`maskCost (s ∪ t) ≤ maskCost s + maskCost t` and strict bundle discount `maskCost univ < maskCost {0} + maskCost {1}`) on `subadditiveBundleGame` where full unraveling fails, and proves the exact 3-atom mixed-equilibrium dichotomy `ThreeAtom.MixedPBE π ↔ 2 π₀ < π₁ ∨ 5 π₀ + 2 π₁ < π₂` (excluding mixed equilibria on the uniform prior).
2. **`MultiattrDisclosure.verrecchia_ftc_phase_transition_and_three_concrete_laws`** — Evaluates multi-attribute silence-simplex integrals `silenceIntegral` directly via the Fundamental Theorem of Calculus over valid differentiable i.i.d. laws `IsValidIID L`: proves supercritical interior fixed-point existence (`1 < gamma L n`, `phi L n (B - τ) < B - τ`), exhibits a valid uniform-law weak-endpoint counterexample (`phi L 3 (B - τ) = B - τ` with no open-interior fixed point), and derives exact slopes and fixed-point dichotomies on `[0, 10]` across `K = 2` uniform (`γ = 1`, complete unraveling), `K = 3` uniform (`γ = 3/2`, unique interior root of `PU3`), and `K = 2` linear density `f(x) = x/50` (`γ = 4/3`, unique interior root of `PL2`).
3. **`MultiattrDisclosure.unified_carbon_game_farrell_failure_and_menu_equilibrium`** — Establishes on ONE unified $2^{[2]}$ Carbon instance `CarbonUnified.CarbonInstance` the baseline cutoff `cutoffP = (39 + √3641)/10`, the exact second-attribute incentive threshold `NoProfitableRevealY ↔ 63/20 ≤ c₂`, complete 4-channel failure of Farrell single-message neologisms, general `NoBoundaryTie` menu stability, and the verified 2-item `IsBayesianMenuEquilibrium` resolving the baseline inefficiency.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
