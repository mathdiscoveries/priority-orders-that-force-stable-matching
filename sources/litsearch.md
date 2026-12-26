# Search log

> This package omits the external scripts described here.

Claim: Which priority orders force stable matching: exact classification, with and without refusals
Role: novelty.
Written with the external script (the literature-search skill).

## Restatements

### Restatement A (Graph Theory / Bipartite Line-Graph Dynamics & Edge-Priority Local Search)
Let $G = (M \cup W, E)$ be a bipartite graph with $|M| = p \ge 1$, $|W| = q \ge 1$ ($E = M \times W$ for $K_{p,q}$ without refusals; arbitrary $E \subseteq M \times W$ with refusals), equipped with strict linear orders on the incident edges at every vertex (inducing a preference orientation on adjacent edges in the line graph $L(G)$). A strict total order $P$ on $M \times W$ defines a deterministic local-search transition on matchings $\mu \subseteq E$ (independent sets of $L(G)$): pick the $P$-first edge $e \in E \setminus \mu$ that strictly dominates all incident edges of $\mu$ at both endpoints, delete those incident edges, and insert $e$. For fixed $(p,q)$ and a profile $\sigma = (\sigma_m)_{m \in M} \in (S_q)^M$ specifying the permutation of $m$'s incident-edge ranks induced by $P$ on $\{m\}\times W$ (with arbitrary interleaving across $m \in M$), the transition graph has no cycle reachable from $\emptyset$ (equivalently, no cycle at all) across all vertex preferences and all compatible $P$ if and only if $\sigma$ satisfies the exact prefix/head/almost-increasing conditions of Theorem I (for $K_{p,q}$), Theorem II (for all $E \subseteq M\times W$), or Theorem III (for bounded-degree lists on $M$).
- *Search lead:* deterministic edge-priority matching dynamics, line-graph kernel/independent-set local search, bipartite blocking-edge selection rules, absorbing paths in stable matching graphs.
- *Search executed (Restatement A):* `scholar` (keyed), query `"bipartite" "stable matching" "blocking" "priority" OR "order" "cycle" OR "terminate"`, returned 10 results (local search for SMTI, distributed stable matching, non-bipartite / 3-sided matchings, combinatorics of stable matchings); none classify deterministic fixed-priority blocking-pair order profiles.

### Restatement B (Game Theory / Deterministic Resolving Rules & Coalition Better-Response Dynamics)
In a two-sided matching market (marriage game) with $|M|=p$, $|W|=q$, strict preferences, and acceptable pairs $E \subseteq M \times W$, a fixed strict total priority order $P$ on $M \times W$ defines a deterministic *resolving rule* (coalition-selection policy) for Roth–Vande Vate / Knuth pairwise better-response dynamics toward the core (stable matchings). Grouping $P$ by the within-man rank-order profile $\sigma = (\sigma_m)_{m \in M} \in (S_q)^M$ (while quantifying universally over all preference profiles, all interleavings of men in $P$, and either $E = M\times W$ or all $E \subseteq M\times W$), the claim classifies exactly which profiles $\sigma$ guarantee convergence to the core from the empty matching (equivalently from every matching): Theorems I, II, and III.
- *Search lead:* deterministic resolving rules in marriage problems, gender-consistent / men-consistent / priority-based blocking-pair selection rules, acyclicity of better-response dynamics in two-sided matching.
- *Search executed (Restatement B):* `core` (keyed) was unavailable due to daily API cap (`CORE_DAY_CAP: 950`); fallback searches run on `zbmath` (query `resolving rules blocking pairs marriage stable matching`, returned 1 result: Dimitrov–Kasper–Yang 2018) and `arxiv` (query `(abs:"resolving rule" OR abs:"blocking pair" OR abs:"better-response") AND (abs:"marriage" OR abs:"stable matching") AND (abs:"cycle" OR abs:"converg" OR abs:"path to stability")`, returned 5 results); none classify which within-man priority-order profiles force deterministic settling.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T18:32:39Z | oeis |  |  | stable matching blocking pair | 10+ | 10 | records/20261225T183239Z-oeis-stable-matching-blocking-pair.json |
| 2026-12-25T18:32:40Z | zbmath |  |  | Gender consistent resolving rules in marriage problems | 1 | 1 | records/20261225T183240Z-zbmath-gender-consistent-resolving-rules-in-mar.json |
| 2026-12-25T18:32:40Z | hexagon |  |  | blocking pair priority order stable matching cycle settle | 0 | 0 | records/20261225T183240Z-hexagon-blocking-pair-priority-order-stable-matc.json |
| 2026-12-25T18:32:39Z | datacite |  |  | Abeledo OR Dimitrov AND (stable OR marriage OR blocking) | 123 | 10 | records/20261225T183239Z-datacite-abeledo-or-dimitrov-and-stable-or-marria.json |
| 2026-12-25T18:32:39Z | arxiv |  |  | abs:"blocking pair" AND abs:"stable matching" AND (abs:"priority" OR abs:"order" OR abs:"resolving") | 8 | 8 | records/20261225T183239Z-arxiv-abs-blocking-pair-and-abs-stable-matchin.json |
| 2026-12-25T18:32:55Z | zbmath |  |  | Transformation from arbitrary matchings to stable matchings Tamura | 1 | 1 | records/20261225T183255Z-zbmath-transformation-from-arbitrary-matchings.json |
| 2026-12-25T18:32:55Z | scholar |  | novelty | "bipartite" "stable matching" "blocking" "priority" OR "order" "cycle" OR "terminate" |  | 10 | records/20261225T183255Z-scholar-bipartite-stable-matching-blocking-prior.json |
| 2026-12-25T18:32:55Z | zbmath |  |  | Paths to marriage stability Abeledo Rothblum | 2 | 2 | records/20261225T183255Z-zbmath-paths-to-marriage-stability-abeledo-roth.json |
| 2026-12-25T18:33:04Z | zbmath |  |  | resolving rules blocking pairs marriage stable matching | 1 | 1 | records/20261225T183304Z-zbmath-resolving-rules-blocking-pairs-marriage.json |
| 2026-12-25T18:33:04Z | arxiv |  |  | (abs:"resolving rule" OR abs:"blocking pair" OR abs:"better-response") AND (abs:"marriage" OR abs:"stable matching") AND (abs:"cycle" OR abs:"converg" OR abs:"path to stability") | 5 | 5 | records/20261225T183304Z-arxiv-abs-resolving-rule-or-abs-blocking-pair.json |
| 2026-12-25T18:35:06Z | zbmath |  |  | Paths to marriage stability | 12 | 10 | records/20261225T183506Z-zbmath-paths-to-marriage-stability.json |

## Corrections of 2026-12-25

This file is a copy of the search log evidence/litsearch.md, except for the wording of this section and for some author names. The author names in some of its lines differ from the names first logged, and two entries below say where. The first log keeps the old names.

- C5, and the mentions of arXiv:2007.07121 in C1 and under "Not searched": this copy has the right authors, Garg & Hu (Vijay K. Garg and Changyong Hu). The first log has "Garg & Hoang".
- C6: this copy has the right authors of arXiv:1211.2169, Cseh & Skutella (Ágnes Cseh and Martin Skutella, 2012). The first log has "Biro et al."
- C1, and its mention under "Not searched": the full text of Abeledo and Rothblum (1995) has since been read (library text PR-0338). It proves Theorem 4.2 and has no converse and no weaker sufficient order.

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | zbmath | doi:10.1016/0166-218X(94)00026-A | Paths to marriage stability | relative | Not opened (ScienceDirect HTTP 403); Theorem 4.2 quoted in Liu et al. (JMLR 2021, Theorem 15) proves gender-consistent blocking-pair orders reach a stable matching from any start, and Garg & Hu (arXiv:2007.07121) note their cycling example for best blocking pairs; no classification of within-man order profiles. |
| C2 | zbmath | doi:10.1016/j.dam.2018.03.056 | Gender consistent resolving rules in marriage problems | relative | Abstract (Semantic Scholar): "We assume that a resolving rule guides the selection and show that two axioms (independence and top optimality) transform such a rule into a gender consistent one... As shown by Abeledo and Rothblum (1995), stable matchings can be reached..." Axiomatic characterization of resolving rules, not a classification of settling priority profiles. |
| C3 | web | https://www.cs.ox.ac.uk/people/paul.goldberg/papers/2sided-jrnl.pdf | Uncoordinated Two-Sided Matching Markets | relative | Ackermann et al. (2010/2011): proves exponential lower bounds for random better-response and best-response dynamics and gives a best-response cycle; does not classify deterministic fixed-priority orders by within-man rank permutations. |
| C4 | arxiv | arXiv:2504.01280 | Matching, Unanticipated Experiences, Divorce, Flirting, Rematching, Etc | relative | Studies decentralized matching with unawareness and preference changes under randomized friction dynamics (prob 1-eps mutual optimal blocking pair); different model from deterministic fixed-priority blocking-pair dynamics with fixed strict preferences. |
| C5 | arxiv | arXiv:2007.07121 | Improved Paths to Stability for the Stable Marriage Problem | relative | Garg & Hu (2020): constructs an O(n^2)-length path to stability and closest stable matching algorithm; cites Abeledo & Rothblum (1995) for a best-blocking-pair cycle, but does not classify fixed-priority orders. |
| C6 | arxiv | arXiv:1211.2169 | Paths to stable allocations | relative | Cseh & Skutella (2012): analyzes better-response and best-response paths in capacitated stable allocation markets (polynomial better-response path, exponential best-response); does not classify deterministic priority-order profiles in one-to-one marriage markets. |
| C7 | zbmath | doi:10.1016/0097-3165(93)90051-9 | Transformation from arbitrary matchings to stable matchings | relative | Abstract (Semantic Scholar): "we give a counter-example in which some matching cannot be transformed to any stable matching by b-interchanges." Studies Knuth b-interchanges (remarrying divorced partners) and existential reachability, not deterministic priority-driven single-leaving dynamics. |
| C8 | arxiv | arXiv:1906.12274 | Reaching Stable Marriage via Divorces is Hard | relative | Proves NP-hardness and parameterized intractability of deciding existential reachability of a stable matching via Knuth divorce operations; unrelated to deterministic priority-order settlement classification. |
| C9 | arxiv | arXiv:2403.12183 | Fragile Stable Matchings | relative | Studies randomized Roth-Vande Vate blocking-pair dynamics (any unstable matching can reach any stable matching, exponential convergence time); does not classify deterministic fixed-priority order profiles. |
| C10 | web | https://www.jmlr.org/papers/volume22/20-1429/20-1429.pdf | Bandit Learning in Decentralized Matching Markets | relative | Liu, Ruan, Mania, Jordan (JMLR 2021): studies decentralized bandit learning in matching markets; Theorem 15 quotes Theorem 4.2 in Abeledo and Rothblum (1995): "Given any unstable matching mu_0, there exists a sequence of blocking pairs of length at most N^4... results from resolving blocking pairs in a player-consistent order". |
| C11 | arxiv | arXiv:2609.20176 | Stable Matchings and Their Histories: Historical Reachability under Population Shocks | relative | Studies reachability of stable matchings under sequential entry/exit population shocks with proposal-chain restabilization; explicitly distinguishes itself from blocking-pair dynamics. |
| C12 | web | https://proceedings.mlr.press/v108/liu20c/liu20c.pdf | Competing Bandits in Matching Markets | relative | Liu, Mania, Jordan (AISTATS 2020): studies multi-armed bandit learning in matching markets; cites Theorem 4.2 in Abeledo and Rothblum (1995) for gender-consistent blocking-pair sequences; does not classify priority orders. |
| C13 | web | kolinhuang0427/open-math-results | gruner 1106.1236 unlabeled reachability (local refuter entry) | irrelevant | Refuter target on Gruner-Radmacher-Thomas (arXiv:1106.1236) connectivity games over dynamic networks; unrelated to stable matching priority-order blocking-pair dynamics. |
| C14 | web | https://github.com/ethduke/settled-conjectures/blob/main/trotignon-1308.6139/README.md | trotignon 1308.6139 (local refuter entry) | irrelevant | Refuter README counting graph counterexamples to Trotignon 3.2 and Wang 6.24; unrelated to stable matching blocking-pair dynamics. |
| C15 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/bauwens-1311.2092-k-of-c-given-x-k/TARGET.md | bauwens 1311.2092 k of c given x k (local refuter entry) | irrelevant | Refuter target on Bauwens (arXiv:1311.2092) plain vs prefix Kolmogorov complexity; unrelated to stable matching dynamics. |
| C16 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/cfk-1995-total-coloring-split/TARGET.md | cfk 1995 total coloring split (local refuter entry) | irrelevant | Refuter target on total coloring of split graphs (Chen-Fu-Ko 1995); unrelated to stable matching dynamics. |
| C17 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/hemaspaandra-1997-easy-sets-arrows/TARGET.md | hemaspaandra 1997 easy sets arrows (local refuter entry) | irrelevant | Refuter target on Hemaspaandra et al. (arXiv:cs/9907035, Acta Informatica 1997) computational complexity of easy sets; unrelated to stable matching dynamics. |
| C18 | web | https://github.com/vmoney12/math-conjecture-hunts/blob/main/oeis/LOG.md | oeis (local refuter entry) | irrelevant | Conjecture hunt log testing OEIS integer sequence conjectures; unrelated to stable matching priority-order dynamics. |
| C19 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/aaronson-2005-bshouty-min-circuit-ratio/TARGET.md | aaronson 2005 bshouty min circuit ratio | irrelevant | Refuter target on Aaronson (2005) oracle separations and circuit size ratios; unrelated to stable matching dynamics. |
| C20 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/agrawal-tr97-060-bp-obdd-sat-gap/TARGET.md | agrawal tr97 060 bp obdd sat gap | irrelevant | Refuter target on Agrawal-Thierauf (1997) satisfiability for probabilistic ordered branching programs; unrelated to stable matching dynamics. |
| C21 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/ajpu-tr01-056-reg-res-opt/TARGET.md | ajpu tr01 056 reg res opt | irrelevant | Refuter target on Alekhnovich et al. (2001) exponential separation between regular and general resolution; unrelated to stable matching dynamics. |
| C22 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/aravind-1407.7156-planar-hfree-ed/TARGET.md | aravind 1407.7156 planar hfree ed | irrelevant | Refuter target on Aravind-Sandeep-Sivadasan (arXiv:1407.7156) polynomial kernelization of H-free edge deletion; unrelated to stable matching dynamics. |
| C23 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/arvind-vijayaraghavan-tr08-052-orbit-gapl/TARGET.md | arvind vijayaraghavan tr08 052 orbit gapl | irrelevant | Refuter target on Arvind-Vijayaraghavan (2008) Orbit Problem in the GapL hierarchy; unrelated to stable matching dynamics. |
| C24 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/brandt-1001.0529-matrix-elimination/TARGET.md | brandt 1001.0529 matrix elimination | irrelevant | Refuter target on Brandt-Fischer-Holzer (arXiv:1001.0529) iterated dominance, matrix elimination, and matched paths; unrelated to stable matching priority-order dynamics. |
| C25 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/cfvl-1109.4729-firefighter-planar/TARGET.md | cfvl 1109.4729 firefighter planar | irrelevant | Refuter target on fixed-parameter tractability of Maximum k-Vertex Protection (firefighter problem) on planar graphs; unrelated to stable matching dynamics. |

## Unavailable

- core: the external script exit 3 at 2026-12-25T18:32:55Z: "refused: cap CORE_DAY_CAP: 950 CORE requests today, UTC (cap 950)"

## Not searched

- Paywalled / HTTP-403 publisher full-text PDFs on ScienceDirect for Abeledo & Rothblum (1995), Dimitrov, Kasper & Yang (2018), and Tamura (1993); these were adjudicated via verbatim abstracts from Semantic Scholar and full-text secondary accounts in Liu et al. (JMLR 2021), Liu et al. (AISTATS 2020), and Garg & Hu (arXiv:2007.07121).
- Keyed CORE API (`CORE_DAY_CAP: 950` daily cap reached); Restatement B was searched via free arXiv and zbMATH queries instead.
- Print monographs not freely digitized (e.g., Manlove 2013 *Algorithmics of Matching Under Preferences*, Knuth 1976 *Mariages stables*), paywalled MathSciNet reviews, and unindexed working papers or seminar notes.
