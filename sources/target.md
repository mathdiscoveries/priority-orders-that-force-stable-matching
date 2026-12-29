# Which priority orders force blocking-pair dynamics to settle? Exact classification, with and without refusals

## The main claim in plain words

Men and women re-match repeatedly: the first acceptable pair on a fixed priority list who prefer each other to their current situation forms, leaving old partners single. Abeledo and Rothblum (1995) showed this always stops if the list follows every man's preferences. We determine exactly which orders of each man's pairs guarantee stopping, for all market sizes. If people may refuse partners and each side has at least 4 members, only preference order works.

For every number of men and women we determine exactly which orderings of each man's own pairs guarantee that priority-driven blocking-pair dynamics reach a stable matching, both when all pairs are acceptable and when partners may be refused; with refusals and at least four agents per side, only full preference order works.

The precise statement is Theorems I, II and III below, taken together. "Guarantee" is meant for profiles: a profile guarantees settling if every market and every priority order of the kind described settles. What it says about at least four agents on each side is Theorem II (A′).

## Definitions

**Market.** M is a set of p ≥ 1 men and W a disjoint set of q ≥ 1 women. So both sides are nonempty throughout: where the text speaks of every number of men and women, of all market sizes or of arbitrary numbers of men and women, positive numbers are meant. Every agent has a strict total ranking of the whole opposite side (rank 0 = best). A set E ⊆ M × W of *acceptable* pairs is given; pairs outside E can never be formed. (This is the usual model with unacceptable partners: (m,w) ∉ E if one of the two refuses the other. Since women may refuse any men, every E can arise.) Being single is worse than any acceptable partner. The market has *no refusals* if E = M × W.

A *matching* is a set of pairwise disjoint pairs of E, possibly empty or partial. A pair (m,w) ∈ E *blocks* a matching μ if m and w are not matched to each other in μ and each strictly prefers the other to their situation in μ (their partner, or being single). A matching without a blocking pair is *stable*.

**Dynamics.** P is a strict total order on M × W. From a starting matching μ₀, while a blocking pair exists, take the P-first blocking pair (m,w), dissolve the current matches of m and of w (abandoned partners become single), and match m with w. The run is deterministic. It *settles* if it reaches a stable matching. Otherwise it eventually repeats a matching and cycles forever.

**Words.** A word of length ℓ is a permutation of 0, 1, …, ℓ−1, written as a sequence; S_ℓ is the set of these words. The *identity* of length ℓ is 01…(ℓ−1).

**Order types and profiles.** For a man m, σ_m ∈ S_q is the sequence of m's own ranks of the women, in the order in which P lists the pairs {m} × W. For q = 4, the word 0123 means that P lists m's pairs in his own preference order, and 1302 means that P lists his second choice first, then his fourth, his first and his third. A *profile* is a family σ = (σ_m)_{m∈M} ∈ (S_q)^M. The interleaving of different men's pairs in P is not part of the profile.

**Settling.** Let p, q be given.
 - σ *settles without refusals* from the empty matching (from every start) if, in every market with E = M × W, for all rankings and every P with within-man order types σ, the run from the empty matching (from every starting matching) settles.
 - σ *settles with refusals* from the empty matching (from every start) if the same holds for all rankings, every set E and every P with within-man order types σ.

**Head and delay.** For q ≥ 2 the *head* of σ_m is the ordered pair of its first two letters, written one after the other. The letters keep their values, so the head of 120 is 12, and a head need not be a word of length two in the sense above. A word is *almost increasing* if its nonzero letters appear in increasing order; for such a word of length at least 1, which therefore contains the letter 0, its *delay* is the number of letters before 0. The almost increasing words of length 4 are 0123, 1023, 1203, 1230, with delays 0, 1, 2, 3.

## Theorem I (no refusals)

Let p, q ≥ 1 and let σ be a profile.

**(A) min(p,q) ≥ 4.** Put h = min(p−1, q). The following are equivalent:
 1. σ settles without refusals from the empty matching;
 2. σ settles without refusals from every start;
 3. every σ_m begins with 0, 1, …, h−1 in this order. The remaining q − h letters may come in any order, which may differ from man to man.

**(B) min(p,q) = 3.** The following are equivalent:
 1. σ settles without refusals from the empty matching;
 2. σ settles without refusals from every start;
 3. either every head is 01 or 10, or exactly one head is 12 and all the other heads are 01. The letters after the head may come in any order.

**(C) min(p,q) ≤ 2.** Every profile settles without refusals from every start.

## Theorem II (refusals allowed)

Let p, q ≥ 1 and let σ be a profile.

**(A′) min(p,q) ≥ 4.** The following are equivalent:
 1. σ settles with refusals from the empty matching;
 2. σ settles with refusals from every start;
 3. every σ_m is the identity.

**(B′) min(p,q) = 3.** The following are equivalent:
 1. σ settles with refusals from the empty matching;
 2. σ settles with refusals from every start;
 3. every σ_m is almost increasing, and either all delays are at most 1, or exactly one man has a positive delay.

**(C′) min(p,q) ≤ 2.** Every profile settles with refusals from every start.

## Theorem III (lists of bounded length)

In a market with acceptable set E, the *list* of a man m is the set of his acceptable women, and his *short type* is the word of length |list| obtained as follows: rank the women of his list 0, 1, 2, … by his preferences, and write these ranks in the order in which P lists the corresponding pairs. Let Σ be a nonempty set of words of length ≥ 1 (lengths may differ). Call a market with order P a *Σ-market* if the short type of every man with a nonempty list belongs to Σ. The numbers of men and women are arbitrary. The following are equivalent:
 1. in every Σ-market the run from the empty matching settles;
 2. in every Σ-market every run, from every starting matching, settles;
 3. every word in Σ is an identity, or every word in Σ has length at most 2.

More precisely, for every word s of length at least 3 and every word t that is not an identity (s = t is allowed) there is a market in which every man's short type is s or t and whose run from the empty matching cycles.

**The quantifiers in full.** In each theorem, if the stated condition holds, then every run of every market of the kind described reaches a stable matching. For failure there are two different assertions. Fix p, q, a class R of markets of this size and a profile σ. Consider the guarantee that every market in R with every order P of profile σ settles from the empty matching. If it fails, then there exist a market and an order P of the kind described for which the run from the empty matching cycles forever. This does not say that every such market cycles. Conversely, one such cycle disproves the guarantee. For min(p,q) ≥ 3, Theorems I and II identify failure of their respective profile tests with failure of this guarantee for markets without refusals and for arbitrary markets, respectively. In III, failure of condition 3 gives a word s in Σ of length at least 3 and a nonidentity word t in Σ, possibly s itself. The sharper form above gives a Σ-market and an order whose run from the empty matching cycles forever.

## Consequences

1. **When refusals matter.** If p ≥ q, or min(p,q) ≤ 2, the conditions of Theorems I and II are the same. If 3 ≤ p < q, the condition of Theorem II is strictly stronger. For p = 4, q = 5, the type 01243 is harmless for every man without refusals, but with refusals a single man of type 01243 allows a cycle. For (p,q) = (3,4) there are, up to permuting the men, 26 settling profiles without refusals and 6 with refusals.
2. **Square markets without refusals (p = q = n).** For n ≥ 4 a profile settles (from the empty matching, or equivalently from every start) if and only if every σ_m is the identity. For n = 3 the settling profiles are, up to permuting the men, exactly (012,012,012), (012,012,102), (012,102,102), (102,102,102) and (012,012,120). For n ≤ 2 every profile settles.
3. **Counting.** Without refusals the number of settling profiles in (S_q)^M is ((q−h)!)^p when min(p,q) ≥ 4, it is 11·((q−2)!)³ when p = 3 ≤ q, and 2^p + p when q = 3 ≤ p. With refusals it is 1 when min(p,q) ≥ 4 and 2^p + p(q−2) when min(p,q) = 3; in the last case there are p + q − 1 settling profiles up to permuting the men.
4. **List length two is the exact limit.** If every man has at most two acceptable women, every run settles, for every order P. If one man has three acceptable women and all other men have two, there can be a cycle from the empty matching, even if P lists the three pairs of that one man in his own preference order.

## Prior work

That every run settles from every start when P is consistent with all men's preferences (all σ_m are the identity) is a theorem of Abeledo and Rothblum (Paths to marriage stability, Discrete Applied Mathematics 63 (1995), 1–12).

## Concrete cycles, for calibration

Men and women are numbered from 0. Entry i of a woman's rank vector is her rank of man i. P is given by the sequence of men whose next pair is listed: the j-th listed pair of man i is the pair with the woman whose rank for i is the j-th letter of his type.

- No refusals, p = 3, q = 4, profile (0123, 0123, 1302). Men's lists, best first: 1023, 2103, 0132. Women's rank vectors: 012, 102, 120, 210. P: 111120000222. From the empty matching the run enters a cycle of length 7.
- No refusals, p = q = 4, profile (1023, 0123, 0123, 0123). Men's lists: 3210, 0132, 1203, 0312. Women's rank vectors: 0312, 1230, 2031, 2103. P: 2131133232000012. Cycle of length 12.
- No refusals, p = 4, q = 5, profile (01324, 01234, 01234, 01234). Men's lists: 03124, 31204, 02134, 20134. Women's rank vectors: 3210, 1302, 0312, 3012, 1320. P: 11110300322032231302. Cycle of length 6.
- With refusals, p = 3, q = 4, profile (0123, 0123, 0132), which settles without refusals. Woman 3 refuses all men. Man 0 ranks 0, 2, 1, 3, man 1 ranks 2, 0, 1, 3, man 2 ranks 0, 3, 1, 2 (best first). Rank vectors of women 0, 1, 2: 102, 021, 120. The acceptable pairs (man, woman) are listed by P in the order (2,0), (1,2), (2,2), (1,0), (0,0), (0,2), (2,1), (1,1), (0,1); the three pairs with woman 3 are inserted so that the types are as stated. The run from the empty matching enters a cycle of length 6.
- Short lists, p = q = 4, short types (012, 10, 10, 10). Men's lists, best first: 213, 31, 02, 10. Women's rank vectors: 1230, 3012, 1203, 0123. P, on the acceptable pairs: 100022133. Cycle of length 9.
