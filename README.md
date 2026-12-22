# Multi-Attribute Verifiable Disclosure on $2^{[K]}$: Dimensional Silence-Pool Phase Transition and Menu-Neologism Equilibria

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of multi-attribute costly verifiable disclosure on $2^{[K]}$, the dimensional phase transition $K\gamma_1 > 1$ of Verrecchia silence pools, single-message neologism failure, and menu-neologism equilibria ([`10.5281/zenodo.25430045`](https://doi.org/10.5281/zenodo.25430045)).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430045`](https://doi.org/10.5281/zenodo.25430045)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`MultiattrDisclosure.hard_disclosure_optimal_and_silence`** — optimal positive-surplus subset disclosure and silence criterion.
2. **`MultiattrDisclosure.two_channel_covariance_nonneg`** — discrete FKG/Harris two-channel covariance nonnegativity and strictness.
3. **`MultiattrDisclosure.verrecchia_dimensional_phase_transition`** — unraveling at `K=2` uniform (`Kγ₁ = 1`) vs. unique positive silence-pool roots at `K=3` uniform (`3/2 > 1`) and `K=2` linear (`4/3 > 1`).
4. **`MultiattrDisclosure.single_neologism_failure_on_hypercube`** — failure of single-message neologisms on `2^[2]` (`p = (39 + √3641)/10`).
5. **`MultiattrDisclosure.menu_neologism_pool_equality_and_bayes`** — exact pool equality `StrictPool = Pool` and Bayesian price invariance.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `MultiattrDisclosure/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `MultiattrDisclosure/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `MultiattrDisclosure.lean` — top-level bridge connecting `MultiattrDisclosure/Core.lean` to the `Challenge.lean` surface.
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
