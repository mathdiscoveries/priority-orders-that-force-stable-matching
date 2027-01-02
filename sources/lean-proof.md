# The written proof and the Lean proof

This table follows `proof.md` from start to end. For each lemma or separate argument it names the Lean theorem that proves it, or the theorem that replaces it. "Proved" means that the Lean theorem has the content of the written step. "Replaced" means that Lean takes another route or states the step in another form, and the last column says what Lean proves. File names are those in `PriorityOrdersThatForceStableMatching/`. All theorems are in the namespace `PriorityOrdersThatForceStableMatching`.

No cited result is a hypothesis of any theorem.

## Periodic runs

Sections 1 to 7 of `proof.md` argue about the periodic part of a run that does not settle. In Lean this is the structure `Cyc A B` in `Cyc.lean`: a run indexed by all times `n = 0, 1, 2, …`, with a period `T ≥ 1`, in which the first blocking pair `(a n, b n)` is formed between the times `n` and `n + 1`. Rankings and priorities are injective functions to the natural numbers, and smaller is better or earlier. `CyclesForever.exists_cyc` (`Dynamics.lean`) turns a run from a matching that cycles forever into such an object with the same rankings, priorities and acceptable pairs, and `settles_of_no_cyc` turns the absence of such objects into settling. "Before" and "after" in the written proof become statements about times that are large enough, and `Cyc.recur` says that every time of the cycle recurs arbitrarily late.

A theorem named `Cyc.false_of_…` says that no such object with the stated properties exists.

## Section 1: conventions and the normal form

| Step in `proof.md` | Lean | Status |
|---|---|---|
| A run that does not settle is eventually periodic | `run_entersCycle`, `not_settles_iff` (`Dynamics.lean`) | Proved. `run_entersCycle` holds for every infinite run, and `not_settles_iff` says that a run from a matching does not settle exactly when it cycles forever. |
| Monotonicity (Mon) | `Cyc.Acc.mono`, `Cyc.Acc.mono_of_no_switch` (`Cyc.lean`) | Proved in the form of its last statement: if no switch away from `v` occurs between two times and `v` accepts `g` at the later time, she accepts him at the earlier time. |
| Lemma 1 | `Cyc.exists_switch` (`Cyc.lean`) | Proved, with switches at arbitrarily late times. |
| Lemma 2, the normal form | `Cyc.normal`, `Cyc.normal_normal` (`Cyc.lean`) | Replaced. Lean deletes no man and no woman. `Cyc.normal` is the same run in which only the pairs formed in the cycle are acceptable and pairs that are matched all the time are erased. In it every matched pair and every blocking pair is a pair formed in the cycle, because both must be acceptable. Men who never move are allowed in the later theorems, so (N1) for men is not needed. |
| (N3) and "a pattern of an almost increasing word is almost increasing" | `Cyc.Id.normal`, `Cyc.AI.normal`, `Cyc.Good.normal` (`LastPair.lean`), `Cyc.Mild.normal` (`ThreeMen.lean`) | Replaced. The conditions on types are stated for the acceptable women of a man, with ranks and priorities of the whole market. These four theorems say that the conditions pass to `Cyc.normal`. |
| (∗) | `Cyc.Normal.exists_isLast`, `Cyc.IsLast.star` (`Cyc.lean`) | Proved in the form in which it is used: if `v` accepts `g` just before a step that forms the last pair, and `(g, v)` is not that pair, then `g` is matched at that time to a woman he prefers to `v`. |

## Section 2: at most two agents on one side

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Proposition 3, two women | `Cyc.two_women_aux`, `Cyc.false_of_two_women` (`TwoAgents.lean`) | Proved. The first theorem is one half of the chain of four inequalities. |
| Proposition 3, symmetry of the two sides | `Cyc.dual` (`Cyc.lean`), `Cyc.false_of_two_men` (`TwoAgents.lean`) | Proved. |
| Proposition 3 for markets | `settles_of_min_le_two` (`Sufficiency.lean`) | Proved, for every set of acceptable pairs and every start. |

## Section 3: the last pair

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Lemma 4 | `Cyc.last_pair` (`LastPair.lean`) | Proved. |
| Corollary 5 | `Cyc.false_of_id` (`LastPair.lean`), `acceptable_order_settles` (`Sufficiency.lean`) | Proved for preference order on acceptable pairs. The compared `preference_order_settles` specializes this to the identity profile on all pairs. |

## Section 4: three men

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Theorem 6 | `Cyc.false_of_three_men` (`ThreeMen.lean`) | Proved, with the five steps of the written proof. The condition `Cyc.Mild` says that of any three acceptable women of a man the worst is listed last, for every man, or that one man lists his acceptable women in an almost increasing order and all others list them in preference order. |
| The condition on words gives the condition on the run | `mild_of_words`, `settles_of_mild` (`Sufficiency.lean`) | Proved. |

## Section 5: three women

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Lemma 7 | `Cyc.first_switch` (`ThreeWomen.lean`) | Proved. That the man prefers `z` to the woman he leaves is part of what a step is (`Cyc.blk_m`). |
| Theorem 8 | `Cyc.false_of_three_women` (`ThreeWomen.lean`) | Proved, with the four steps of the written proof, under the condition `Cyc.Mild`. |
| Theorems 6 and 8 for profiles | `settlesFromEvery_of_words` (`Sufficiency.lean`) | Proved, for `min p q = 3`. |

## Section 6: lists of length at most two

| Step in `proof.md` | Lean | Status |
|---|---|---|
| (3) and Step 1 of Theorem 9 | inside `Cyc.Normal.false_of_short` (`ShortLists.lean`) | Proved. |
| Steps 2 to 4 of Theorem 9 (chains) | `Cyc.Normal.false_of_short`, `Cyc.false_of_short` (`ShortLists.lean`) | Replaced, see below. |
| Theorem 9 for markets | `settles_of_short` (`Sufficiency.lean`), first part of `list_length_two_limit` (`Classification.lean`) | Proved. |

*The proof of Theorem 9 without chains.* Let `k` be a time at which the last pair `(m, x)` is formed. Let `D` be the set of pairs `(f, g)` such that `f` is matched to `g` at time `k`, `g` is his favourite, and he loses her at time `k` or later. By Step 1 of the written proof, `D` is not empty. Consider the first time at which one of these men loses his favourite `g`. If `g ≠ x`, the man who takes `g` was at his own favourite at time `k`, by (3), and he lost her earlier, a contradiction. So `(f, x)` is in `D` for some `f`. The woman `x` is left by a partner at some later time. So there is a first time `s ≥ k` at which a man `h` leaves a woman `g` with `(f, g)` in `D` for some `f`. Up to time `s` the women of the pairs in `D` only improve. If `h = m`, then `g` is the woman whom `m` held at time `k`, who is not his favourite, a contradiction. If `h` held `g` at time `k`, she is his favourite and he does not leave her. Otherwise `h` took `g` between the times `k` and `s`. By (3) he was at his favourite `w` at time `k`, and he lost her, so `(h, w)` is in `D`. At time `s` he goes to `w`, so she accepts him then, and by monotonicity she accepts him at time `k`, when she holds him. This is a contradiction.

## Section 7: no refusals and fewer men than women

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Lemma 10, idle men | `Cyc.restrict`, `Cyc.restrict_active`, `Cyc.card_restrict` (`MoreWomen.lean`) | Replaced. Lean deletes all men who never move, and the women whom they hold, in one step. The number of women minus the number of men does not go down. |
| Lemma 10, types of the smaller market | inside `Cyc.false_of_top` (`MoreWomen.lean`) | Replaced. If `p'` men are left, the `p' - 1` best remaining women of a man are among his `p - 1` best women in the whole market, since at most `p - p'` women were deleted. So the list still has them first and in his preference order. |
| Admissible types, core and outer women | `Cyc.Core` (`FreeTail.lean`) | Replaced by the properties that are used: there are `p - 1` core women, their pairs come first, an outer woman is the favourite or worse than all core women, and the list has two women in preference order if the worse one is a core woman and the better one is not the favourite. |
| (O) | `Cyc.Core.outer`, `Cyc.Core.outer_free` (`FreeTail.lean`) | Proved. |
| There are steps that are not slides | inside `Cyc.Core.last_pair` (`FreeTail.lean`) | Proved. |
| (H) | `Cyc.Core.high` (`FreeTail.lean`) | Proved, for every outer woman whom a man who moves holds. The pair of a moving man and a woman he holds at some time is formed again in the cycle, and the Lean theorem has no exception for the favourite. |
| Lemma 11 | `Cyc.Core.last_pair` (`FreeTail.lean`) | Proved. |
| Theorem 12 | `Cyc.false_of_three_core` (`MoreWomen.lean`), `settlesFromEvery_of_heads` (`Sufficiency.lean`) | Proved. If some man never moves, at most two men are left and Proposition 3 applies. |
| Theorem 13 | `Cyc.Core.false_of_incr` (`FreeTail.lean`), `Cyc.false_of_top` (`MoreWomen.lean`), `settlesFromEvery_of_prefix` (`Sufficiency.lean`) | Replaced. There is no induction on `p` and no use of Theorem 12, because all idle men are deleted at once. The theorem holds for all `p ≤ q`. |

## Section 8: reduction lemmas

All reductions use one simulation theorem, `Embeds.not_settles` (`Simulation.lean`): if the small market does not settle from the empty matching, a larger market that contains it, with frozen pairs of mutual favourites added, does not settle from the matching of the frozen pairs. `exists_frozen` (`Simulation.lean`) says when that matching is reached from the empty one, and `not_settles_of_parts` (`Enlarge.lean`) builds the priority list. The run of the small market is followed with possible waiting times, as in the written proof of Lemma 15.

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Patterns of a word on a set of letters | `IsPattern` (`Reductions.lean`), `exists_pattern` (`ThreeByThree.lean`) | Proved: every word has a pattern on every set of letters. |
| `{0, …, k - 1}` is valid | `isValid_castLE` (`NecessityThree.lean`) | Proved. |
| Lemma 14, extra man | `restrict_complete` (`Reductions.lean`) | Proved, for any number of extra men, as the case in which every set of letters is the whole set. |
| Lemma 15, restriction | `restrict_complete` (`Reductions.lean`) | Proved, together with extra men and with a permutation of the men. |
| Lemma 16, extra couple | `extra_couple` (`Reductions.lean`) | Proved. |
| Lemma 17, isolating a submarket | `restrict_refusals` (`Reductions.lean`) | Proved. |
| Lemma 18, blocked women | `blocked_women` (`NecessityShort.lean`) | Proved. The number of couples is the length of `t` plus the sum of the lengths of the words of the old men, not the maximum. |

## Section 9: necessity in Theorem I

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Lemma 19, the 51 markets | `cert_001`, …, `cert_555` (`Cert33A.lean`, `Cert33B.lean`, `Cert33C.lean`), `not_settles_rows33` (`ThreeByThree.lean`) | Proved. The kernel checks each table of a run with `decide +kernel`. |
| Lemma 19, all unlisted profiles | `unlisted33_rows`, `not_settles_33` (`ThreeByThree.lean`) | Proved. `Unlisted33` describes the unlisted profiles: some word lists 2 before 1, or one word lists 2 before 0 and the word of another man lists 1 before 0. |
| Lemma 20 | `cert34_00`, `cert34_01`, `cert34_10`, `cert34_11` (`Cert4.lean`), `not_settles_34` (`NecessityThree.lean`) | Proved. Lean checks the run for each of the four profiles, where the written proof follows one run and exchanges the two women whom the man concerned never takes in this run. |
| Lemma 21 | `cert44_0`, …, `cert44_5` (`Cert4.lean`), `not_settles_rows44` (`NecessityFour.lean`) | Proved. |
| Remark after Lemma 21 on other certificates | none | Not formalized. It reports a computation with eleven markets that the written proof does not use. Lean does not prove that four, or seven, fixed choices are enough for all the profiles. That all these profiles do not settle is proved by `not_settles_33` and `not_settles_44`. |
| Remark after Lemma 21 on the valid sets of `1302` | `valid_sets_1302` (`Remarks.lean`), `square_markets` (`Counting.lean`) | Replaced. Lean proves less than the remark. `valid_sets_1302` says: if a set of three letters is valid for `1302`, its pattern is `102` or `120`; if it is valid for `0123` or for `0132`, its pattern is `012`. It does not say which sets are valid for `1302`, nor which of the two patterns belongs to which set. The bounds are enough for the reason given in the remark, because by `square_markets` the profiles `(012, 012, 102)` and `(012, 012, 120)` settle without refusals. That the certificate of Lemma 20 cannot be obtained by Lemma 15 is not stated as a theorem, and no other step uses the remark. |
| Section 9.2 | `three_aux`, `not_settles_of_three` (`ThreeByThree.lean`), `heads_of_settles` (`NecessityThree.lean`) | Replaced. `heads_of_settles` treats all `p ≥ 3` and `q ≥ 3` at once, so 9.2 and 9.3 are one argument. |
| Lemma 22 | `head_cases` (`NecessityThree.lean`) | Proved, for `q ≥ 3` and with the good heads as further cases. In case (ii) the theorem gives the two valid sets and the order in which the word lists their letters, without saying which letters they are. |
| Section 9.3 | `heads_of_settles` (`NecessityThree.lean`) | Proved. |
| Section 9.4, `n = 4` | `extra_couple_44`, `rows44_cover`, `not_settles_44` (`NecessityFour.lean`) | Proved. |
| Section 9.4, `n ≥ 5` | `not_settles_square` (`NecessityFour.lean`) | Proved. |
| Section 9.5 | `prefix_of_settles` (`NecessityFour.lean`) | Proved. |

## Section 10: necessity in Theorem II

| Step in `proof.md` | Lean | Status |
|---|---|---|
| `min p q ≥ 4` | `one_of_settles` (`NecessityFour.lean`) | Proved. |
| `min p q = 3` | `not_settles_of_three_refusals` (`ThreeByThree.lean`), `words_of_settles` (`NecessityThree.lean`) | Proved, for all `p ≥ 3` and `q ≥ 3`. |

## Section 11: necessity in Theorem III

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Lemma 23 | `short_0`, …, `short_5`, `short_market` (`CertShort.lean`) | Proved, as non-settling runs. By `not_settles_iff` these runs cycle forever. |
| Remark after Lemma 23 | `short_market_size` (`Remarks.lean`) | Proved: if every man has the short type `012`, `102` or `10` and `p ≤ 3` or `q ≤ 3`, every run settles. The Lean proof does not extend the lists by unacceptable women. |
| Necessity | `short_lists_not_settle` (`NecessityShort.lean`), `short_lists_cycle` (`Classification.lean`) | Proved. |

## Section 12: the threshold

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Observation 24 | `tail_step` (`Remarks.lean`) | Proved. The condition `p ≤ q` is not needed, because a woman outside the `p - 1` best ones exists. |
| The example `(01324, 01234, 01234, 01234)` | `exC_hasType`, `exC_entersCycle` (`Cycles.lean`) | Proved. |
| An unlisted profile does not force a cycle | `Cyc.false_of_common_ranking` (`TwoAgents.lean`), `common_ranking_settles` (`Sufficiency.lean`) | Replaced. Instead of an induction over the men, Lean looks at the best man among those who move in the cycle. He is never dumped, so he would have to improve forever. |
| Refusals destroy the free tail | `exD_hasType`, `exD_entersCycle` (`Cycles.lean`), `exD_settles` (`Classification.lean`) | Proved for the example. |

## Section 13: conclusion

| Step in `proof.md` | Lean | Status |
|---|---|---|
| Theorem I | `settlement_without_refusals` (`Classification.lean`) | Proved. |
| Theorem II | `settlement_with_refusals` (`Classification.lean`) | Proved. |
| Theorem III | `settles_of_isWordMarket` (`Sufficiency.lean`), `settlement_short_lists` (`Classification.lean`) | Proved. |
| Failure of a guarantee | `unsettled_profile_cycles` (`Dynamics.lean`), `short_lists_cycle` (`Classification.lean`) | Proved for a fixed profile at positive sizes. For Theorem III, a word of length at least three and a nonidentity word in the set give the cycling market. |
| Consequence 1 | `heads_iff_words` (`Classification.lean`), `refusals_irrelevant`, `swapLast_profile`, `refusals_matter` (`Counting.lean`) | Proved. |
| Consequence 2 | `square_three`, `square_markets` (`Counting.lean`) | Proved. |
| Consequence 3 | `ncard_prefix`, `ncard_classes`, `ncard_head`, `settles_iff_delays` (`Delays.lean`), `one_of_prefix` (`Classification.lean`), `ncard_delays`, `ncard_delay_multisets`, `settling_profile_counts` (`Counting.lean`) | Proved. `ncard_prefix` counts the words that begin with `0` through `h - 1`, and `one_of_prefix` says that a word of length `q` that begins with `0` through `q - 2` is the identity, which is the case `p ≥ q`. An almost increasing word is given by its delay, so the profiles in (B') are counted as vectors of delays. |
| Consequence 3, the number 26 | `count_three_four` (`Counting.lean`) | Replaced. The kernel counts the multisets of three words among the six words of length 4 with a good head, instead of using the formula `C(2t+2, 3) + t C(t+1, 2)`. |
| Consequence 4 | `list_length_two_limit` (`Classification.lean`) | Proved. |

Section 14 describes computations that support the written proof. They are not steps of it and are not formalized.
