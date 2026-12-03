# Coverage map data: Ecology

Date: 2 Dec 2026.
Repo: richardsondx/lean-ecology.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 44. Other Lean work covers 2. Neither covers (the gap) 4. Total 50.

## Populations (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Population count, one birth step | Science in Lean covers | richardsondx/lean-ecology, Floor.lean landed file, Population.oneBirth adds exactly one individual, proved |
| 2 | Exponential growth doubling | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02, expPop, expPop_zero, expPop_one_doubling, expPop_two_doublings, expPop_step, expPop_example, expPop_example_one |
| 3 | Logistic growth limit | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02, logisticStep, logisticIter, logisticStep_at_capacity, logisticStep_le_capacity, logisticStep_ge_self, logisticStep_gap_not_wider, logisticIter_le_capacity, logisticIter_ge_start |
| 4 | Age structure and growth | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02, AgeClasses, AgeClasses.total, ageStep, totalPopulation, ageStep_juveniles, ageStep_adults, ageStep_total, ageStep_adults_ge, totalPopulation_cons |
| 5 | Mark-recapture population estimate | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave2, lincolnEstimate, lincolnEstimate_mul_recaptured, recaptured_mul_lincolnEstimate, lincolnEstimate_all_recaptured, lincolnEstimate_zero_recaptured, lincolnEstimate_example, lincolnEstimate_example_two |
| 6 | Metapopulation patch rescue | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave2, rescueStep, rescueStep_le_total, rescueStep_ge_occupied, rescueStep_full, rescueStep_no_rescue, rescueStep_example, rescueStep_example_cap |
| 7 | Allee effect threshold | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave2, alleeStep, alleeStep_of_le, alleeStep_lt_of_le, alleeStep_of_gt, alleeStep_gt_of_gt, alleeStep_zero, alleeStep_example_below, alleeStep_example_above |
| 8 | Life table survival curve | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave2, lifeStep, lifeStep_le, lifeStep_eq, survivalCurve, survivalCurve_head, survivalCurve_length, survivalCurve_all_le, survivalCurve_example, survivalCurve_example_no_deaths |

## Interactions between species (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 9 | Predator-prey cycles, Lotka-Volterra | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave3, predation, predation_le_prey, predation_le_catch, predation_eq_catch, predation_no_predators, lvPreyNext, lvPreyNext_add_predation, lvPreyNext_le, lvPreyNext_no_predators, lvPredNext, lvPredNext_le, lvPredNext_add_deaths, predation_example, lvPreyNext_example, lvPredNext_example |
| 10 | Competitive exclusion | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave3, exclusionStep, exclusionStep_of_ge, exclusionStep_of_lt, exclusionStep_fst_gt_of_ge, exclusionStep_snd_lt_of_ge, exclusionStep_eq, exclusionStep_example, exclusionStep_example_two |
| 11 | Mutualism benefit balance | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave3, mutualStep, mutualStep_fst, mutualStep_snd, mutualStep_fst_ge, mutualStep_snd_ge, mutualStep_fst_gt, mutualStep_fst_no_partner, mutualStep_example, mutualStep_example_two |
| 12 | Parasite load effect | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave3, parasiteLoss, parasiteLoss_le_hosts, hostAfterParasites, hostAfterParasites_add_loss, hostAfterParasites_le, hostAfterParasites_no_parasites, hostAfterParasites_heavy, hostAfterParasites_example, hostAfterParasites_example_heavy |
| 13 | Keystone species removal | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave4, keystoneLoss, keystoneLoss_pos, afterKeystoneRemoval, afterKeystoneRemoval_le, afterKeystoneRemoval_add_loss, afterKeystoneRemoval_lt, afterKeystoneRemoval_no_dependents, afterKeystoneRemoval_example, keystoneLoss_example |
| 14 | Apparent competition | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave4, apparentPredators, apparentPredators_ge, apparentPredators_no_preyA, apparentPreyBLoss, apparentPreyBLoss_le, apparentPreyBAfter, apparentPreyBAfter_add_loss, apparentPreyBAfter_no_preyA, apparentPredators_example, apparentPreyBAfter_example |
| 15 | Pollination network links | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave4, possibleLinks, possibleLinks_zero_plants, possibleLinks_comm, possibleLinks_example, pollinationLinks, pollinationLinks_nil, pollinationLinks_cons, pollinationLinks_example |

## Food webs and ecosystems (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 16 | Trophic level energy share | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave4, trophicNext, trophicNext_le, trophicNext_lt, trophicLoss, trophicNext_add_loss, trophicLevel, trophicLevel_zero, trophicLevel_le, trophicNext_example, trophicLevel_example |
| 17 | Food chain length limit | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave5, chainEnergy, chainEnergy_zero, chainEnergy_le, chainEnergy_one_eq_zero_of_lt, chainEnergy_three_eq_zero_of_lt, chainEnergy_example, chainEnergy_example_three, chainEnergy_example_limit |
| 18 | Nutrient cycle residence time | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave5, residenceTime, residenceTime_mul_outflow_le, residenceTime_mul_outflow, residenceTime_zero_stock, residenceTime_le_stock, residenceTime_example, residenceTime_example_two |
| 19 | Primary production from light | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave5, primaryProduction, primaryProduction_zero_light, primaryProduction_zero_rate, primaryProduction_mono_light, primaryProduction_double_light, primaryProduction_pos, primaryProduction_example, primaryProduction_example_two |
| 20 | Decomposition rate factors | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave5, decompLoss, decompLoss_le, litterAfterDecomp, litterAfterDecomp_add_loss, litterAfterDecomp_le, litterAfterDecomp_zero_temp, litterAfterDecomp_zero_moisture, litterAfterDecomp_heavy, litterAfterDecomp_example, litterAfterDecomp_example_heavy |
| 21 | Ecosystem respiration balance | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave6, totalRespiration, totalRespiration_eq, netEcosystemProduction, netEcosystemProduction_le, netEcosystemProduction_add_respiration, netEcosystemProduction_no_respiration, netEcosystemProduction_balanced, totalRespiration_example, netEcosystemProduction_example, netEcosystemProduction_example_sink |
| 22 | Top-down and bottom-up control | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave6, bottomUpGain, topDownLoss, topDownLoss_le, plantAfterControl, plantAfterControl_add_loss, plantAfterControl_le, plantAfterControl_no_herbivores, plantAfterControl_no_nutrients, bottomUpGain_example, plantAfterControl_example, plantAfterControl_example_top_down |

## Biodiversity and sampling (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Species richness count | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave6, richness, richness_nil, richness_zero_cons, richness_pos_cons, richness_le_length, richness_singleton_pos, richness_example, richness_example_none, richness_example_all |
| 24 | Shannon diversity index | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave6, log2Fuel, log2Floor, log2Floor_zero, log2Floor_one, log2Floor_example, log2Floor_example_ten, shannonScaled, shannonScaled_nil, shannonScaled_singleton, shannonScaled_le, shannonScaled_example, shannonScaled_example_single, shannonScaled_example_four |
| 25 | Species-area curve | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave7, speciesArea, speciesArea_zero_coef, speciesArea_zero_area, speciesArea_zero_exponent, speciesArea_one_exponent, speciesArea_mono_area, speciesArea_pos, speciesArea_example, speciesArea_example_two |
| 26 | Sampling effort and completeness | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave7, foundAfterSurvey, foundAfterSurvey_le_pool, foundAfterSurvey_ge_found, foundAfterSurvey_full, foundAfterSurvey_no_new, completenessPercent, completenessPercent_le, completenessPercent_zero_found, completenessPercent_complete, foundAfterSurvey_example, foundAfterSurvey_example_cap, completenessPercent_example, completenessPercent_example_two |
| 27 | Endemism share | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave7, nonEndemic, endemic_add_nonEndemic, nonEndemic_le, endemicPercent, endemicPercent_le, endemicPercent_zero_endemic, endemicPercent_all_endemic, nonEndemic_example, endemicPercent_example, endemicPercent_example_two |
| 28 | Evenness from shares | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave7, maxShannonScaled, evennessPercent, evennessPercent_le, evennessPercent_nil, evennessPercent_singleton, evennessPercent_example, evennessPercent_example_four, evennessPercent_example_uneven |
| 29 | Rarefaction curve form | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave8, rarefactionCurve, rarefactionCurve_zero_sample, rarefactionCurve_zero_max, rarefactionCurve_le_max, rarefactionCurve_no_halfSat, rarefactionCurve_example, rarefactionCurve_example_two |

## Landscapes and evolutionary ecology (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Habitat patch connectivity | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave8, connectedNeighbours, connectedNeighbours_nil, connectedNeighbours_cons_le, connectedNeighbours_cons_far, connectedNeighbours_le_length, connectivityPercent, connectivityPercent_le, connectivityPercent_nil, connectedNeighbours_example, connectivityPercent_example |
| 31 | Edge effect depth | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave8, interiorSide, interiorSide_zero_depth, interiorSide_le, interiorSide_eq_zero_of_le, interiorArea, interiorArea_le_total, edgeArea, edgeArea_add_interior, interiorSide_example, edgeArea_example |
| 32 | Corridor use by animals | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave8, corridorMovers, corridorMovers_le_animals, corridorMovers_le_capacity, corridorMovers_zero_width, corridorMovers_all, corridorArrivals, corridorArrivals_add_losses, corridorArrivals_le_movers, corridorMovers_example, corridorArrivals_example |
| 33 | Island biogeography balance | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave9, islandImmigration, islandImmigration_le_missing, islandImmigration_zero_at_pool, islandSpeciesNext, islandSpeciesNext_le_pool, islandSpeciesNext_add_extinct, islandSpeciesNext_no_extinction, islandImmigration_example, islandSpeciesNext_example |
| 34 | Local adaptation gradient | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave9, adaptationLoss, adaptationLoss_le, localFitness, localFitness_add_loss, localFitness_le, localFitness_home, localFitness_far, localFitness_example, localFitness_example_far |
| 35 | Phenology shift with warming | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave9, phenologyShift, phenologyShift_le, phenologyDay, phenologyDay_add_shift, phenologyDay_le, phenologyDay_no_warming, phenologyDay_heavy, phenologyDay_example, phenologyDay_example_two |
| 36 | Giving-up density in foraging | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-02-wave9, givingUpDensity, givingUpDensity_eq, givingUpDensity_ge_metabolic, givingUpDensity_zero_costs, patchRemaining, patchRemaining_le_initial, patchRemaining_le_givingUp, patchRemaining_eq_givingUp, harvestedAmount, harvestedAmount_add_remaining, harvestedAmount_zero_of_le, givingUpDensity_example, harvestedAmount_example, harvestedAmount_example_poor |

## Conservation, invasion and disease (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Extinction risk from range size | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03, extinctionRisk, extinctionRisk_le, extinctionRisk_add_range, extinctionRisk_zero_of_ge, extinctionRisk_pos_iff, extinctionRisk_mono_range, extinctionRisk_example, extinctionRisk_example_safe |
| 38 | Minimum viable population | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03, mvpDeficit, mvpDeficit_le, mvpDeficit_add_pop, mvpDeficit_eq_zero_iff, mvpDeficit_pos_iff, mvpDeficit_mono_pop, mvpDeficit_example, mvpDeficit_example_viable |
| 39 | Invasive spread speed | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03, spreadFront, spreadFront_zero_periods, spreadFront_ge_start, spreadFront_step, spreadFront_mono_speed, spreadFront_mono_periods, spreadFront_zero_speed, spreadFront_example, spreadFront_example_two |
| 40 | Reserve design, one large or several small | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03, reserveEffectiveLarge, reserveEffectiveSmall, reserveEffectiveLarge_le, reserveEffectiveSmall_le, reserveEffectiveSmall_one, reserveEffectiveSmall_le_large, reserveEffectiveSmall_mono_count, reserveEffectiveLarge_example, reserveEffectiveSmall_example |
| 41 | Galton-Watson branching process | Other Lean work covers | Lean 4 and Mathlib formalisations registered in the Palomar registry, branching processes and the infection tree under an SIR epidemic model, checked 2 Dec 2026 |
| 42 | Infection tree height in epidemics | Other Lean work covers | Lean 4 and Mathlib formalisations registered in the Palomar registry, branching processes and the infection tree under an SIR epidemic model, checked 2 Dec 2026 |
| 43 | Wildlife disease spillover path | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03-wave3, wildlifeToLivestock, livestockToHuman, spilloverPathCases, wildlifeToLivestock_le, livestockToHuman_le, spilloverPathCases_le, spilloverPathCases_zero_wild, spilloverPathCases_zero_bridge, spilloverPathCases_mono_wild, spilloverPathCases_example, spilloverPathCases_example_cap |
| 44 | Restoration success measure | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03-wave3, restoredEffective, restorationDeficit, restorationPercent, restoredEffective_le_target, restoredEffective_le_restored, restoredEffective_add_deficit, restorationDeficit_eq_zero_iff, restorationDeficit_pos_iff, restoredEffective_mono_restored, restorationPercent_zero, restorationPercent_full, restorationDeficit_example, restorationPercent_example, restorationPercent_example_cap |

## Climate impacts and management (6)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 45 | Species range shift poleward | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03-wave3, rangeCentre, rangeCentre_le_pole, rangeCentre_ge_start, rangeCentre_zero_decades, rangeCentre_zero_shift, rangeCentre_mono_decades, rangeCentre_mono_shift, rangeCentre_example, rangeCentre_example_pole |
| 46 | Ocean species depth shift | Science in Lean covers | richardsondx/lean-ecology, Core.lean file on branch steward/coverage-2026-12-03-wave3, speciesDepth, speciesDepth_le_limit, speciesDepth_ge_start, speciesDepth_zero_decades, speciesDepth_zero_shift, speciesDepth_mono_decades, speciesDepth_mono_shift, speciesDepth_example, speciesDepth_example_limit |
| 47 | Fire regime change | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 48 | Harvest quota from growth | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 49 | Rewilding trophic cascade | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 50 | Carbon stored in restored habitat | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-ECOLOGY.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
