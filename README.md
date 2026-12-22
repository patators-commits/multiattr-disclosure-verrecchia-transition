# Multi-Attribute Verifiable Disclosure on $2^{[K]}$: PBE Unraveling, the $K\gamma_1 > 1$ Verrecchia Phase Transition, and Bayesian Menu-Neologism Equilibria

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of multi-attribute costly verifiable disclosure on $2^{[K]}$, Perfect Bayesian Equilibrium (`PBE`) unraveling, the measure-theoretic $K\gamma_1 > 1$ Verrecchia silence-pool phase transition and shell dichotomy, 4-channel failure of Farrell single-message neologisms on $2^{[2]}$, and constructive finite-prior Bayesian menu-neologism equilibria ([`10.5281/zenodo.25430045`](https://doi.org/10.5281/zenodo.25430045)).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430045`](https://doi.org/10.5281/zenodo.25430045)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`MultiattrDisclosure.verifiable_disclosure_pbe_unraveling_and_obstructions`** — Grossman–Hart–Milgrom skeptical floor existence, full-unraveling `PBE` iff `Marginal`, flat-price maximal-disclosure optimality vs. subadditive `bundleCost` unraveling failure, and 3-atom equilibrium non-existence.
2. **`MultiattrDisclosure.verrecchia_general_k_gamma_phase_transition_and_shell_dichotomy`** — general measure-theoretic phase transition `1 < K c f / F ⟹ ∃ δ > 0, phi L δ = δ`, global unraveling `phi L2 δ < δ` (`δ > 0`) for `K = 2` uniform (`Kγ₁ = 1`), and unique interior Bayesian silence fixed points `phi L (τ t*) = τ t*` for `K = 3` uniform (`3/2 > 1`) and `K = 2` linear (`4/3 > 1`).
3. **`MultiattrDisclosure.hypercube_baseline_equilibrium_and_four_channel_neologism_failure`** — baseline `2^[2]` Bayesian consistency at `p = (39 + √3641)/10`, complete 4-channel impossibility of credible Farrell single-message neologisms across `∅, {1}, {2}, {1, 2}`, and zero uniform neologism-gap separation.
4. **`MultiattrDisclosure.bayesian_menu_neologism_stability_and_carbon_resolution`** — concrete finite-prior `bayesPoolMean` invariance (`StrictPool = Pool` under `NoBoundaryTie`), constructive 6-type 2-item `IsBayesianMenuEquilibrium` resolving the `2^[2]` Carbon inefficiency, and boundary-tie sharpness.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `MultiattrDisclosure/Defs.lean` — shared transparent game, measure-theoretic disclosure law, and Bayesian menu definitions matching `Challenge.lean` definitionally.
- `MultiattrDisclosure/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `MultiattrDisclosure.lean` — top-level PBE, Verrecchia phase-transition, 4-channel neologism, and constructive menu-equilibrium proofs exporting the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
