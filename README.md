# lean-ecology

[![Lean](https://github.com/richardsondx/lean-ecology/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-ecology/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

Ecology in Lean: definitions for populations, food webs, diversity, and extinction risk, stated in Lean. This library holds Lean-checked proofs for its bench problems. 47 of its 48 bench proofs are standalone.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib is the community mathematics library for Lean. Mathlib covers many areas, including probability and analysis. This library does not import Mathlib. It uses Lean core only. |
| **THIS PROGRAM** · [Science in Lean](https://github.com/richardsondx/science-in-lean) |
| This library is one of the nine libraries of Science in Lean. The floor of ecology comes first. |
| **ADJACENT** · [Physics in Lean](https://github.com/richardsondx/physics-in-lean) → · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → · [lean-biology](https://github.com/richardsondx/lean-biology) → · [lean-climate-science](https://github.com/richardsondx/lean-climate-science) → |
| Physics in Lean, Physlib, and CSLib cover physics and computer science. Biology owns evolution mechanisms, ecology owns wild populations. This library is separate from all of them. It builds the checked layer for populations, food webs, diversity, and extinction risk. |

## Coverage

Libraries in this program for this field: 1. This repo is this program's library for the field. Earlier Lean work on parts of this field exists. This README names it in the Coverage section.

The chart sorts the 50 bench problems for ecology, in 7 subfields. Each problem sits in exactly one set.

- Ecology in Lean covers 48 of the 50 problems on this program's own ecology bench. Covers means the repo states the bench task, or a recorded form of that task's class, and proves it.
- Other Lean work covers: 2 problems.
- Neither covers (the gap): 0 problems.

Who the other work is: Lean 4 and Mathlib formalisations in the Palomar registry, for both problems, the Galton-Watson branching process and the infection tree height.

![Coverage chart: Ecology in Lean, other Lean work, and the gap](docs/coverage-chart.png)

Rule: ours means a landed library in this repo states the bench task or a recorded form of that task's class. The bench is ours: no external bench exists for this field. Full list: docs/coverage-map.md. Each problem in docs/coverage-map.md names its source.
## Part of Science in Lean

This project is part of [Science in Lean](https://github.com/richardsondx/science-in-lean). Science in Lean builds early Lean libraries for nine science fields. Lean type-checks every definition, and Lean checks every proof.

## Phases

- Floor: the first definitions, so a claim in this field can be stated in Lean.
- Core: bench problem proofs for each part of the coverage tree. Textbook theorems in general form are a later layer, in progress under Steward.
- Advanced: research level results, with no fixed end date.

The full phase list sits in [COVERAGE.md](COVERAGE.md).

## Charter

Steward maintains this repo under [CHARTER.md](CHARTER.md). The charter sets the health bounds: CI green, sorry count 0, and axioms inside the allowlist only.

## License

MIT. See [LICENSE](LICENSE).
