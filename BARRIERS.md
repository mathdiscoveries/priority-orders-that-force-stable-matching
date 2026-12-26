# Formalization Status (`PriorityOrdersThatForceStableMatching`)

**Remaining barriers: 0. No compared theorem has an external hypothesis.**

All 14 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use at most the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `settlement_classification` | proved | `Classification` |
| 2 | `settlement_without_refusals` | proved | `Classification` |
| 3 | `settlement_with_refusals` | proved | `Classification` |
| 4 | `settlement_short_lists` | proved | `Classification` |
| 5 | `short_lists_cycle` | proved | `Classification` |
| 6 | `run_settles_or_cycles` | proved | `Dynamics` |
| 7 | `unsettled_profile_cycles` | proved | `Dynamics` |
| 8 | `refusals_matter` | proved | `Counting` |
| 9 | `square_markets` | proved | `Counting` |
| 10 | `settling_profile_counts` | proved | `Counting` |
| 11 | `list_length_two_limit` | proved | `Classification` |
| 12 | `preference_order_settles` | proved | `Sufficiency` |
| 13 | `common_ranking_settles` | proved | `Sufficiency` |
| 14 | `concrete_cycles` | proved | `Classification` |

## Computation in the kernel

The necessity proofs and the concrete cycles use explicit runs of small markets. Each run is given as a table, and the kernel checks with `decide +kernel` that every step is a step of the dynamics and that a matching is repeated.

## Outside the compared statements

- The written proof remarks that eleven other markets give cycles for the same profiles with three men and three women and with four men and four women. This remark is not used and is not formalized.
- The computer searches that support the written proof are not formalized. No theorem depends on them.
- The classification is about profiles. A single market whose profile violates the conditions can still settle, for example if all women rank the men in the same way (`common_ranking_settles`).
- Rankings are strict and the priority list is fixed. Ties and priorities that change over time are not covered.
