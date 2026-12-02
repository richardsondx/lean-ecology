# Coverage, Ecology, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-ecology.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: populations in the wild, food webs, communities, biodiversity, conservation. Watches: climate impacts and disease spread.
- Biology owns evolution mechanisms and genetics. Climate science owns climate drivers. Medicine owns human disease treatment and counts.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds dynamics, graphs, and statistics that ecology needs. Biology in this program owns evolution and inheritance below this level. No checked broad ecology library was verified in this run. Field data tools outside Lean exist, and they are not proof libraries.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Population state and growth rule types.
- Carrying capacity and density terms.
- Species interaction sign matrix.
- Food web as a directed graph type.
- Diversity index definitions.
- Energy flow and nutrient stock types.
- Extinction risk category rules.
- Sampling and estimator definitions.

## Coverage tree, in dependency order
- Part 1: Populations: growth, limits, and age structure.
- Part 2: Competition, predation, and mutualism.
- Part 3: Food webs and trophic levels.
- Part 4: Communities and succession.
- Part 5: Ecosystems: energy and nutrient flows.
- Part 6: Biodiversity measures and sampling.
- Part 7: Landscape ecology and habitat patches.
- Part 8: Evolutionary ecology, owned with biology.
- Part 9: Behavioural ecology basics.
- Part 10: Conservation and extinction risk.
- Part 11: Invasion ecology.
- Part 12: Disease ecology, owned with medicine.
- Part 13: Climate impact interfaces, owned with climate.
- Part 14: Restoration and management accounting.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: lean-biology, Mathlib dynamics and statistics.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
