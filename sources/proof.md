# Proof of Theorems I, II and III

> This package omits the external programs described here.

Notation and statements are those of `target.md`. "(A3)", "(B3)", "(A′3)" and "(B′3)" are the conditions on order types there. A profile is *listed* if it satisfies the condition of Theorem I for its size, and *II-listed* if it satisfies the condition of Theorem II. For min(p,q) ≤ 2 every profile is both.

**Plan.** Section 1 fixes conventions and passes to a normal form in which only the pairs formed in the cycle are acceptable. This is possible because refusals are allowed, and it makes the later arguments short. Section 2 treats min(p,q) ≤ 2. Section 3 shows that in normal form, when all short types are almost increasing, the P-last pair of the cycle is formed by a man leaving a worse partner for his favourite, both taken among the women with whom he forms pairs in the cycle. Sections 4 to 6 prove sufficiency for three men, for three women, and for lists of length two. Section 7 proves sufficiency in Theorem I for 3 ≤ p < q, where the free tail appears; there the normal form is not available. Sections 8 to 11 prove necessity. Section 12 explains the threshold p − 1. Section 13 concludes, and Section 14 separates what is proved from what is computed.

**Credit.** Sufficiency of preference order (every σ_m the identity; Corollary 5 below) is due to Abeledo and Rothblum (Paths to marriage stability, Discrete Appl. Math. 63 (1995), 1–12); it is reproved here in a few lines. That blocking-pair dynamics can cycle is also known (Knuth 1976; Abeledo and Rothblum, as reported by Garg and Hu, arXiv:2007.07121; Ackermann et al., SIAM J. Comput. 40 (2011), for best responses in a 3 × 3 market). Dimitrov, Kasper and Yang (Discrete Appl. Math. 247 (2018), 147–151) derive such orders from axioms on the rule that selects the blocking pair. Lemma 4 adapts a method of Abeledo and Rothblum, to study the last pair of the list that is formed in a cycle. The first comparison with these two papers was based on the abstracts, the zbMATH review of the first (Zbl 0836.05060) and later papers that quote its results. The full text of Abeledo and Rothblum has since been read. Its Theorem 4.2 is the sufficient condition, and it has no converse and no other sufficient order. Of Dimitrov, Kasper and Yang only the abstract was read.

## 1. Conventions and the normal form

**Sizes.** As in `target.md`, every market has p ≥ 1 men and q ≥ 1 women, and numbers of men and women are always positive. So every type σ_g is a word of length q ≥ 1, and it contains the letter 0. In a market of any size a man without acceptable women is in no blocking pair and is always single, and Theorem III imposes no condition on him.

**Heads and delays.** The head of a type of length q ≥ 2 is the ordered pair of its first two letters. The letters keep their values. So the head of 120 is 12, although 12 is not a permutation of 0, 1. The delay is defined for almost increasing words of length at least 1. Such a word contains the letter 0, and its delay is the number of letters before 0.

Write π < π′ when P lists π before π′. For an agent u, "g ≻_u h" means that u prefers g to h. At a given time a woman v *accepts* a man g if (g,v) ∈ E, she does not hold g, and she prefers g to her situation at that time. Otherwise she *refuses* him. So (g,v) blocks if and only if v accepts g and g prefers v to his own situation. A single woman accepts every man g with (g,v) ∈ E.

A step is a *switch* if the man of the pair being formed was matched just before the step. Then he *leaves* his former partner. A man whose partner is taken by another man is *dumped*.

If a run does not settle, it is eventually periodic. We look only at the periodic part, *the cycle*, extended periodically in both time directions. Let C be the set of pairs formed in the cycle.

**Monotonicity (Mon).** A woman's situation gets worse only when her partner switches away from her. So a step that is not a switch worsens no woman, and it strictly improves the woman of the pair formed. Hence, if no switch away from v occurs between two times and v accepts g at the later time, then v accepts g at the earlier time too. (Her earlier situation is no better than her later one, which is worse than g. In particular she did not hold g.)

**Lemma 1.** Every cycle contains a switch.

*Proof.* Otherwise, by (Mon), all women weakly improve at every step and one improves strictly. This is impossible in a periodic sequence. ∎

**Lemma 2 (normal form).** Suppose that a market with acceptable set E and order P has a cycle, and let C be the set of pairs formed in it. Delete all men who never change their situation in the cycle, together with their partners, delete all women who are in no pair of C, and let C be the new set of acceptable pairs. The cycle is also a cycle of this smaller market, and in it:

- (N1) every man changes his situation; every pair that is matched at some time of the cycle belongs to C; every pair of C is formed again and again;
- (N2) every pair that blocks a matching of the cycle belongs to C;
- (N3) the short type of each remaining man is a *pattern* of his original one: some letters are deleted and the others are replaced by 0, 1, 2, … in an order-preserving way.

*Proof.* A man who never changes his situation is in no pair of C, and neither is his partner, since taking her would make him single. If a remaining man is matched to v at some time, he changes his situation later, so the pair is dissolved, and as the matching recurs the pair is formed again. So it is in C, and the deleted women of the second kind are never matched. Hence every matching of the cycle, restricted to the remaining agents, consists of pairs of C. A pair of C blocks in the smaller market exactly when it blocks in the original one. The pair chosen by the original dynamics is in C and is P-first among all blocking pairs of the original market, so it is P-first among those in C. Thus the smaller market makes the same steps. (N2) and (N3) are clear, since men's rankings and P are only restricted. ∎

A pattern of an identity is an identity. A pattern of an almost increasing word is almost increasing: if the letter 0 is kept, the delay does not increase, and if 0 is deleted, the pattern is an identity. So the conditions (A′3), (B′3) and condition 3 of Theorem III pass to the short types in the normal form.

**Ranks and favourites in the normal form.** In the normal form the *list* of a man g is the set of all women v with (g,v) ∈ C. It is not empty, by (N1), so his short type has length at least 1. The normal form changes the set of acceptable pairs, but it does not change what g thinks of the women outside his list, and he may prefer such a woman to women on his list. She refuses him at all times, because their pair is not in C. *Whenever a cycle in normal form is considered, here and in Sections 3 to 6, all ranks that a man gives, and the words favourite, best, second choice and worst for his women, refer to his list in C:* the women v with (g,v) ∈ C get the ranks 0, 1, 2, … by his preferences, as in the definition of the short type, his favourite is the one of rank 0, and his worst woman is the one of the largest rank. For example, a man who ranks all women in the order 0, 1, 2 and has the list {1,2} has the favourite 1, and woman 2 has rank 1 for him.

**Conventions for a cycle in normal form.** Let K = (m,x) be the P-last pair of C. A step that forms K is a *K-step*. Fix one, and let μ be the matching just before it. K is the P-first pair that blocks μ, all blocking pairs lie in C, and all pairs of C other than K are < K. Hence:

**(∗)** *K is the only pair that blocks μ.*

We often use (∗) in this form: *if (g,v) ∈ C, (g,v) ≠ K and v accepts g in μ, then in μ the man g is matched to a woman he prefers to v.*

## 2. min(p,q) ≤ 2

**Proposition 3.** If min(p,q) ≤ 2, every run settles, for all rankings, all E, all P and all starts.

*Proof.* The dynamics, and the class of all E, P and rankings, are symmetric in the two sides. So we may assume q ≤ 2. If q = 1 there are no switches, and Lemma 1 applies. All pairs mentioned below are acceptable, because they are formed in the cycle.

Let q = 2, W = {x,y}, and suppose there is a cycle. Some woman changes partner in it. Let h_v be the best partner of such a woman v during the cycle. She stops holding h_v at some step, and not by taking a better man, so h_v switches to the other woman, whom he prefers. Hence both women change partners. Put a = h_x and b = h_y. Then a prefers y to x and b prefers x to y, so a ≠ b.

Take a step t at which a switches from x to y, and let s < t be the last step before t that forms (a,x). Just before s the man a was single, since he would not switch from y to x. Strictly between s and t there is no switch: a stays at x, and a switch from y to x would mean that x takes a man she prefers to a = h_x. The step s is not a switch either. Just before t the woman y accepts a, so by (Mon) she accepts him just before s. Thus (a,x) and (a,y) both blocked just before s, and

 (a,x) < (a,y).

Just before t the man b is not at y, because y accepts a and b is y's best partner. He is not at x, because a is there. So b is single, and y accepts him because b ≻_y a. Thus (b,y) blocks just before t while (a,y) is chosen, and

 (a,y) < (b,y).

Exchanging the roles of (a,x) and (b,y) gives (b,y) < (b,x) and (b,x) < (a,x). Together (a,x) < (a,y) < (b,y) < (b,x) < (a,x), a contradiction. ∎

## 3. The P-last pair

Call a short type *almost increasing* as in `target.md`: its nonzero letters appear in increasing order. Every word of length at most 2 is almost increasing. Ranks and favourites are those of the lists in C, as fixed in Section 1.

**Lemma 4.** Consider a cycle in normal form in which all short types are almost increasing. Then in μ the man m is matched to a woman z, the woman x is the favourite of m on his list in C, and (m,z) < (m,x). In particular the short type of m is not an identity, and the K-step is a switch.

*Proof.* Suppose first that m is single in μ. Then the K-step is not a switch. Let s be the first switch after it (Lemma 1), made by a man g who goes from y to x′. By (Mon) all women weakly improve from μ until just before s. Since x′ accepts g just before s, she accepts him at all times from μ until then. We have (g,x′) ≠ K, because after the K-step x holds m and does not get worse until just before s, so she does not accept m. By (∗), g is matched in μ to a woman v he prefers to x′, and hence to y. (In particular g ≠ m.) So the pair (g,y) was formed after μ and before s, by a step that is not a switch, that is, when g was single. At that time x′ accepted g, so (g,x′) blocked, and therefore (g,y) < (g,x′). But g prefers v to x′ and x′ to y, and all three women are on his list in C. So x′ and y have nonzero ranks for g, and x′ has the smaller one. As the type is almost increasing, (g,x′) < (g,y). This is a contradiction.

So m is matched in μ to some z, and he prefers x to z. By (N1) (m,z) ∈ C, so (m,z) < (m,x) = K. If x had nonzero rank for m, then z would have a larger nonzero rank, and (m,x) < (m,z), a contradiction. So x has rank 0 on the list of m, that is, she is his favourite there. ∎

**Corollary 5 (Abeledo–Rothblum).** If all short types are identities, every run settles from every start, with or without refusals. ∎

## 4. Three men

**Theorem 6.** Let p = 3 and q ≥ 1, and let σ be almost increasing for every man, with all delays at most 1 or with exactly one positive delay. Then every run settles, for all rankings, all E, all P with types σ and all starts.

*Proof.* Suppose there is a cycle and pass to the normal form. By Proposition 3 three men remain. The hypothesis passes to the short types. All ranks and favourites below refer to the lists in C. By Lemma 4 the short type of m has positive delay, and m is at z in μ, x is his favourite, and (m,z) < (m,x). In both cases of the hypothesis:

(1) *the short types of the two men other than m are almost increasing with delay 0 or 1.*

After the K-step m is at his favourite x. K is formed again later, so m must leave x, and he can do this only by being dumped. Let t* be the first step after the K-step at which he is dumped, let a be the man who takes x at t*, and let b be the third man. So a ≻_x m, and m is at x from the K-step until t*.

*Step 1: in μ the man a is at a woman y whom he prefers to x.* The woman x accepts m in μ, so she accepts a in μ, because a ≻_x m. Now use (∗). Clearly y ≠ x, and y ≠ z because z holds m.

*Step 2: y has rank 0 and x has rank 1 on the list of a.* Let c be a woman on this list, that is (a,c) ∈ C, whom a prefers to x and with (a,c) < (a,x). Just before t* the pair (a,c) does not block, although a prefers x, and hence c, to his situation. So c refuses a. She does not hold a. She is not single either, because a single woman accepts every man with whom she has a pair in C. So she holds another man, who must be b, since m is at x. So there is at most one such woman c. If x had rank at least 2 on the list of a, then the two women of rank 0 and 1 on this list would both be better than x for a, and by (1) their pairs with a would both precede (a,x) in P, a contradiction. Since a prefers y to x, the claim follows.

*Step 3: b takes y from a before t*, and b is at x in μ.* The man a is at his favourite y in μ and does not leave her voluntarily. At t* he goes to x, so he was dumped before, at a first step r between the K-step and t*. Since m is at x at that time, the robber is b. So b ≻_y a. In μ the woman y holds a, so she accepts b, and by (∗) b is in μ at a woman u whom he prefers to y. From the K-step until r the man m stays at x and a stays at y. So b can be dumped only by the K-step itself in this period. If he is not dumped by it, his situation only improves from u, and he does not take y at r. So he is dumped by the K-step, that is, u = x.

Hence, in μ, m is at z, a at y and b at x, all other women are single, and

 a ≻_x m ≻_x b,  b ≻_y a,  x ≻_b y.

*Step 4: x has rank 0 and y has rank 1 on the list of b.* Suppose that some woman c ∉ {x,y} on b's list is better for b than y. Just before r the man m is at x and a is at y, and b is not at c, since he goes to y. So c is single and accepts b, and (b,c) blocks. Hence (b,y) < (b,c). As x and c are both better than y for b, y has rank at least 2 for b. If c has nonzero rank, this contradicts that the type of b is almost increasing. If c has rank 0, then 0 is listed after a letter ≥ 2, hence after 1 as well, so the delay is at least 2, which contradicts (1).

*Step 5: the run after r.* Right after r, m is at x, b is at y, a is single, and all women other than x and y are single. All blocking pairs lie in C, by (N2), so only the women on a man's list matter. The man m is at his favourite. On his list the man b prefers only x to y, and x refuses him because m ≻_x b. So every blocking pair contains a. The woman y refuses a, because b ≻_y a, and x accepts him. By Step 2 all other women on the list of a have rank at least 2 there, so their pairs with a come after (a,x) in P by (1). A woman who is not on the list of a is in no blocking pair with him, wherever P lists their pair. So (a,x) is formed next (this is the step t*).

Now a is at x, b is at y, m is single, and all other women are single. We claim that from now on only m moves. As long as this is so, a is at his second choice, b is at his second choice, y refuses a and x refuses b (a ≻_x m ≻_x b), so every blocking pair contains m. The woman x refuses m. Suppose that m takes y at some step. Then m ≻_y b ≻_y a, so y accepts m in μ, and by (∗) m prefers z to y. Both are on the list of m and have nonzero rank there, as x has rank 0, so (m,z) < (m,y). Just before this step m is not at z, since he goes to y, and a and b are at x and y. So z is single and accepts m, and m prefers z to y and to his situation. So (m,z) blocks and precedes (m,y), a contradiction. So m never takes x or y, and indeed only m moves. Then he improves at every step, which is impossible in a cycle. ∎

## 5. Three women

**Lemma 7 (the first switch after the K-step).** Consider a cycle in normal form in which all short types are almost increasing and the type of every man other than m has delay at most 1. Let z be as in Lemma 4. The first switch after the K-step is made by a man d ≠ m who goes to z from the woman y′ whom he held in μ; here y′ ∉ {x,z}, and z ≻_d y′ and m ≻_z d.

*Proof.* All ranks and favourites refer to the lists in C. The K-step is a switch and recurs, so there is a first switch after it, at a time t₁. Let d go from y′ to x′ at t₁. From the K-step until just before t₁ all women weakly improve. The only woman abandoned at the K-step is z. So:

(2) *if a woman v ≠ z accepts a man g ≠ m just before a step after the K-step, up to and including t₁, then she accepts him in μ.*

(For v = x: after the K-step she holds m or a better man, and in μ she preferred m to her situation.)

*d has been at y′ since the K-step.* Suppose not. Then d formed (d,y′) after the K-step while single. By (Mon) x′ accepted him at that moment, so (d,x′) blocked and (d,y′) < (d,x′), although x′ ≻_d y′.

- Let d = m. He was dumped from x after the K-step, and x does not get worse until t₁, so she does not accept him, and x′ ≠ x. As x is his favourite, x′ and y′ have nonzero ranks, and his type is not almost increasing, a contradiction.
- Let d ≠ m. Since his type is almost increasing with delay at most 1, x′ has rank 0 and y′ rank 1 for him. If x′ ≠ z, then x′ accepts d in μ by (2), and as she is his favourite and does not hold him, (d,x′) blocks μ. This contradicts (∗). So x′ = z and y′ ≠ z. Just before (d,y′) was formed y′ accepted d, so by (2) she accepts d in μ. By (∗) d is matched in μ to a woman better than his second choice, that is, to z. But z holds m, a contradiction.

So d is at y′ right after the K-step. Since m is then at his favourite, d ≠ m. So d was at y′ in μ too, y′ ≠ x because x holds m after the K-step, and y′ ≠ z because z holds m in μ. If x′ ≠ z, then x′ accepts d in μ by (2), and d prefers her to y′, so (d,x′) blocks μ, against (∗). So x′ = z. As (d,z) ∈ C does not block μ and d prefers z to y′, she refuses d in μ, so m ≻_z d. ∎

**Theorem 8.** Let q = 3, p ≥ 3. If every type is 012 or 102, or if one type is 120 and all others are 012, then every run settles, for all rankings, all E, all P with these types and all starts.

*Proof.* Suppose there is a cycle and pass to the normal form. By Proposition 3 exactly three women and at least three men remain. All short types are almost increasing. All ranks, favourites and worst women below refer to the lists in C. By Lemma 4 the short type of m has positive delay, and m is at z in μ, x is his favourite, and (m,z) < (m,x). If the original type of m is 120, all other men have identity types; otherwise all original types are 012 or 102. So:

- (T1) Every man other than m has delay at most 1. If he has three acceptable women in the normal form, his short type is 012 or 102, so P lists his worst woman last.
- (T2) P lists m's woman of rank 1 before his woman of rank 2, if his list has three women.

Let y be the third woman.

**Step 1: the shape of μ.** Let a be the best partner of x during the cycle. Since x changes partners, she stops holding a at some step, and not by taking a better man, so a switches to a woman he prefers to x. Hence a ≠ m. In μ the woman x accepts m, so she does not hold a, and she accepts a. By (∗) a is matched in μ to a woman he prefers to x. She is not z, who holds m. So

 μ(z) = m, μ(y) = a, y ≻_a x.

Let b be the partner of x in μ, if she has one. All men other than m, a, b are single in μ, so (∗) gives:

- (F1) If g ∉ {m,a,b} and (g,v) ∈ C, then v is matched in μ and prefers her partner in μ to g. In particular, if b does not exist, no pair (g,x) with g ∉ {m,a} is in C.

Suppose a man g takes x from m during the cycle. Then g ≻_x m, and m ≻_x b if b exists. So g ≠ b, and g ∉ {m,a,b} is excluded by (F1). Hence

- (F2) only a can take x from m.

**Step 2: the next switch.** Let t₁ be the first switch after the K-step. By (T1) Lemma 7 applies: a man d ≠ m goes to z from a woman y′ ∉ {x,z} whom he held in μ. So y′ = y and d = a. Hence

 z ≻_a y ≻_a x, and

- (F3) m ≻_z a.

Between the K-step and t₁ the man a stays at y, so by (F2) m stays at x. Right after t₁: x holds m, z holds a, y is single, and all other men are single.

**Step 3: a returns to x.** K recurs, so m must leave x. He is at his favourite, so he is dumped, and by (F2) he is dumped by a. Let t* be the first such step after t₁. Between t₁ and t*, x holds m. Since x is a's worst woman, a was single just before t*. By (T1) he lists x last, so y and z both refuse him at that moment. So y holds some g_y ≻_y a, and z holds some g_z ≻_z a. Both pairs were formed after t₁, so they are in C. Neither man is m (who is at x) or a.
 – If g_y ≠ b (or b does not exist), then (F1) gives a = μ(y) ≻_y g_y, a contradiction. So g_y = b and b ≻_y a. By (∗) b, who is at x in μ, prefers x to y.
 – So g_z ∉ {m,a,b}, and (F1) gives m ≻_z g_z.

Right after t*: x holds a, y holds b, z holds g_z, and all other men, including m, are single.

**Step 4: no further switch.** We show that no switch occurs after t*, which contradicts Lemma 1. Suppose t₂ is the first switch after t*. From t* until just before t₂ women only improve.

*x* holds a, her best partner in the cycle, so she accepts nobody up to t₂, and she still holds a just before t₂.

*y holds b until just before t₂, and she is not the woman taken at t₂.* Otherwise consider the first step after t*, up to and including t₂, at which a man g takes y. Then (g,y) ∈ C and g ≻_y b ≻_y a = μ(y). So g ≠ a, b, and by (F1) g = m.
 – If m prefers y to z, then (m,y) ∈ C does not block μ, where m is at z, so a ≻_y m. Contradiction.
 – If m prefers z to y, then z has rank 1 and y rank 2 for m. He does not switch from z to y, and he is not at x, whom a holds. So he takes y as a single man. By (T2) he lists z before y. So z refuses him at that moment, and she holds some g' ≻_z m ≻_z g_z. Hence (g',z) was formed after t*, and (g',z) ∈ C. Here g' ≠ m, g' ≠ a by (F3), and g' ≠ b because b is still at y. So (F1) gives m = μ(z) ≻_z g'. Contradiction.

So the switch t₂ is into z, made by a man who is at x or y, that is, by a or b.
 – *a:* just before t₂ the situation of z is at least as good as g_z ≻_z a, so she refuses a. Contradiction.
 – *b:* he switches from y to z, so he prefers z to y. He also prefers x to y, so y is his worst woman. Let s be the last step before t* that forms (b,y). It comes after t₁, since y was single right after t₁. Just before s the man b was single, because nobody switches to his worst woman. By (T1) he lists y last, so z refused him just before s. We check that nobody switches away from z between s and t₂. Such a switch goes into x or y. From s to t* the woman y holds b throughout, and x holds m until she is taken at t* by the single man a. From t* until t₂ there is no switch. So the situation of z only improves from s until just before t₂, and she still refuses b at t₂. Contradiction.

So there is no switch after t*, contradicting Lemma 1. ∎

## 6. Lists of length at most two

**Theorem 9.** If every man has at most two acceptable women, then every run settles, for all p, q, all rankings, all P and all starts.

*Proof.* Suppose there is a cycle and pass to the normal form. Words of length at most 2 are almost increasing, so Lemma 4 applies: in μ the man m is at z, and his list in C is {x,z} with favourite x. Favourites and second choices of all men refer to their lists in C, which have at most two women. By (∗):

(3) *if (g,v) ∈ C, (g,v) ≠ K and v accepts g in μ, then g has two acceptable women, v is the second, and in μ he is at his favourite.*

We count time from the chosen K-step on. A man who is at his favourite loses her only by being dumped.

*Step 1: a man n who leaves x.* The woman x strictly improves at the K-step, so she gets worse at some later step. Let r be the first such step; there her partner n leaves her. So x is the second choice of n and n ≠ m. Between the K-step and r the woman x only improves, so n took her after the K-step, and n ≻_x m. In μ the woman x accepts m and hence n. By (3) n is in μ at his favourite. He took x, his second choice, later. So he had lost his favourite before that, and he had been dumped from her.

*Step 2: chains.* Let f be a man who in μ is at his favourite and is dumped from her at the K-step or later. Put f₀ = f. Suppose f_i is defined, is in μ at his favourite g_i, and is dumped from her at some step at or after the K-step; let t_i be the first such step.

- If g_i = x, then t_i is the K-step, and the chain ends.
- If g_i ≠ x, then t_i is after the K-step, because only the partner of x is dumped at the K-step. Let f_{i+1} be the robber. The woman g_i has held f_i from μ until t_i, so f_{i+1} ≻ f_i for her and she accepts f_{i+1} in μ. By (3) g_i is the second choice of f_{i+1}, and f_{i+1} is in μ at his favourite g_{i+1}. At t_i he takes his second choice, so he was dumped from g_{i+1} before, and t_{i+1} < t_i.

The times t_i decrease strictly and are not before the K-step, so the chain ends at some g_k = x, and f_k is the partner of x in μ. The chain satisfies

(4) μ(g_i) = f_i, g_i is the favourite of f_i, and g_i is the second choice of f_{i+1} (0 ≤ i < k).

*Step 3: a closed chain.* Take f₀ = n, which is possible by Step 1. Let F = {f₀,…,f_k} and G = {g₀,…,g_k}. Since x is the second choice of n, g₀ ≠ x and k ≥ 1. So the second choice of f₀ is g_k = x. As m is not at his favourite in μ, m ∉ F, and so z = μ(m) ∉ G.

*Step 4: from the K-step on, no man ever leaves a woman of G.* At the K-step only z is left, and z ∉ G. Suppose s is the first later step at which a man h leaves a woman g_i ∈ G. Then g_i is the second choice of h, and he goes to his favourite. From μ until just before s all women of G weakly improve.

- *h = m.* The second choice of m is z ∉ G, a contradiction.
- *h = f_j ∈ F.* He goes to g_j. In μ he was at g_j. He is not there just before s, so he has been dumped from her, by a man she prefers. Since then she has not got worse, so she refuses f_j, a contradiction.
- *h ∉ F ∪ {m}.* In μ the man h is not at g_i, whose partner is f_i ∈ F. So he took g_i after the K-step and before s. At that moment she accepted him, and she has only improved since μ, so she accepts him in μ. By (3) he is in μ at his favourite, and he was dumped from her before he took g_i. So Step 2 applies with f′₀ = h and gives a chain f′₀,…,f′_{k′}, g′₀,…,g′_{k′} = x with f′_{k′} = μ(x) = f_k. By (4), in both chains, each man determines the one before him: f_i is the partner in μ of the second choice of f_{i+1}. So f′_{k′−j} = f_{k−j} for all j ≤ min(k,k′). If k′ ≤ k, then h = f′₀ ∈ F, a contradiction. If k′ > k, then f′_{k′−k} = f₀ = n, and g′_{k′−k−1} is the second choice of n, which is x. But the chain of h ends as soon as it reaches x, that is, only at index k′. This is a contradiction.

But x ∈ G, and n leaves x at the step r after the K-step. This contradiction proves the theorem. ∎

## 7. Theorem I for 3 ≤ p < q: the free tail

If p ≥ q ≥ 3, sufficiency in Theorem I follows from Sections 3 to 5 (see Section 13). In this section 3 ≤ p < q and there are no refusals.

**Lemma 10 (idle men).** Suppose that in a cycle of a market without refusals with p men and q women, p < q, some man g never changes his situation. Then the market without g, and without his partner if he has one, also has a cycle, for the restricted rankings and the restricted P. It has p − 1 men and more than p − 1 women. If p ≥ 5 and every type begins with 0, …, p−2, then every type of the smaller market begins with 0, …, p−3. If p = 4 and every type begins with 0,1,2, then every type of the smaller market begins with 0,1.

*Proof.* No pair formed in the cycle contains g. None contains his partner either, since taking her would make g single. For the remaining agents, the blocking pairs among them are the same in both markets. The chosen pair is P-first among all blocking pairs and is one of theirs, so it is P-first among theirs. Hence the cycle is a cycle of the smaller market. At least q − 1 > p − 1 women remain. At most one letter is deleted from each type, and larger letters drop by one. So a type that began with 0, …, p−2 now begins with 0, …, p−3. ∎

Let 3 ≤ p < q and h = p−1, so 2 ≤ h < q. Call a type σ_g *admissible* if

- the set N_g of its first h letters is {0,…,h−1} or {1,…,h}, and
- the nonzero letters of N_g are listed in increasing order.

All types in a listed profile are admissible: if p ≥ 4, then N_g = {0,…,h−1}; if p = 3, then h = 2, heads 01 and 10 give N_g = {0,1}, and head 12 gives N_g = {1,2}.

Fix admissible types and a cycle in which **every man changes his situation**, in a market without refusals. We do not pass to the normal form here, because that would change the types. A woman is *core* for g if g's rank of her lies in N_g, and *outer* for g otherwise. The h core women of g come first among g's pairs in P. An outer woman of nonzero rank is worse for g than all his core women. An outer woman of rank 0 exists only if N_g = {1,…,h}.

A *slide* is a step in which a man moves from an outer woman of his to another outer woman of his. An *outer entry* is a step in which a single man takes an outer woman.

**(O)** *Suppose (g,v) is chosen, v is outer for g, and just before the step g is single or at an outer woman. Then the p − 1 core women of g are held by the p − 1 other men, one each, and each of them refuses g. In particular all other men are matched, and every other woman except possibly g's own partner is single, including v.*

*Proof.* If g is at an outer woman, her rank is nonzero because he moves away from her. So g prefers each of his core women c to his situation. Also (g,c) < (g,v). Since (g,v) is the P-first blocking pair, c refuses g. She does not hold g, so she holds another man. There are h = p − 1 such women and p − 1 other men. ∎

By (O) a slide takes a single woman, so it dumps nobody and worsens no man. If all steps of the cycle were slides, men would only improve, which is impossible. So the cycle contains steps that are not slides. **Let K = (m,w) be the P-last pair among the pairs formed by non-slide steps of the cycle, and let μ be the matching just before some non-slide step that forms K.** We call this step the K-step. (In this section K, μ and (∗) have this meaning, not that of Section 1.) Every pair formed by a non-slide step is K or is < K. Since K is the P-first blocking pair of μ,

**(∗)** *no pair π < K blocks μ.*

**(H)** *If a man g is, at some time of the cycle, at an outer woman of nonzero rank, then (g,c) < K for every core woman c of g.*

*Proof.* Consider the maximal time interval around this time during which g is matched to outer women. It has a beginning: otherwise g would never be dumped in the cycle, would only improve, and would never change his situation. The step that begins it takes g to an outer woman v₀, and g came from being single or from a core woman. In the second case v₀ is better than a core woman, so v₀ has rank 0 and g cannot get to an outer woman of nonzero rank within the interval. So g was single and the step is not a slide. Hence (g,c) < (g,v₀) ≤ K. ∎

**Lemma 11.** *In μ the man m is matched to a woman z that is core for him, w is his favourite woman, and (m,z) < (m,w).*

*Proof.* **Part 1: m is matched in μ.** Suppose m is single in μ.

(i) *In μ no man is at an outer woman of nonzero rank.* Suppose d is. By (H) and (∗) no pair (d,c) with c core for d blocks μ. Since d prefers each such c to his situation, each such c refuses d, so she is held by a man other than d. She is not held by m, who is single. That leaves p − 2 men for h = p − 1 women, a contradiction.

(ii) By Lemma 1 there is a switch after μ. Let s be the first step, starting with the K-step itself, that is a switch or an outer entry. All steps from μ up to but not including s are formed by single men taking core women. So women weakly improve from μ until just before s.

(iii) *Claim. Let g be a man who is matched just before s, to a woman y. Let x' be a woman whom g prefers to y, and suppose that (g,x') is formed by some non-slide step of the cycle and that y is core for g. Then x' refuses g just before s.* Suppose x' accepts g just before s. By (Mon) x' accepts g in μ and at all times from μ until just before s. We have (g,x') ≠ K: otherwise g = m and x' = w. Since m is single in μ and matched just before s, the K-step precedes s. After the K-step w holds m, and she does not get worse until just before s, so she does not accept m then. Hence (g,x') < K, and by (∗) this pair does not block μ. As x' accepts g in μ, the man g is matched in μ (so g ≠ m) to a woman v he prefers to x', hence also to y. So the pair (g,y) was formed between μ and s. The step forming it was not a switch, so g was single just before it. At that time x' accepted g, so (g,x') blocked, and therefore (g,y) < (g,x'). The ranks satisfy rank v < rank x' < rank y, so rank x' ≥ 1. The set N_g is an interval starting at 0 or 1, and it contains rank y. So it contains rank x'. But the nonzero letters of N_g are listed in increasing order, which gives (g,x') < (g,y). This is a contradiction.

(iv) *s is not a switch.* Suppose g switches at s from y to x'. The K-step is not a switch, so s comes after it. If y were outer for g of nonzero rank, then by (i) g would have come to y after μ and before s, by an outer entry or a switch, which is excluded. So y is core (rank 0 is impossible, as g moves away). Hence s is not a slide. As x' accepts g just before s, this contradicts (iii).

(v) *s is not an outer entry.* Suppose the single man d takes an outer woman v at s. By (O), just before s the core women of d are held by the other p − 1 men and refuse d, and all other women are single. We show that from s on only d moves. Consider the first step after s made by another man g, say from y to x'. Until then only d has moved. The core women of d still hold the same men and refused d all the time, so d has moved only among outer women, which are held by nobody else. So every man other than d has kept his partner since just before s, and all men are matched. In particular g was at y just before s. The woman x' accepts g now. If x' is core for d, her situation is the same as just before s. If x' is outer for d, she was single just before s. In both cases x' accepts g just before s. By (i), and because no outer entry or switch occurs from μ until s, y is not outer of nonzero rank for g. Its rank is not 0 either, as g moves away from y. So y is core for g, the step from y to x' is not a slide, and (iii) gives a contradiction. Hence only d moves after s, and he improves at every step. This is impossible in a cycle.

By (iv) and (v) the step s cannot exist, a contradiction. So m is matched in μ.

**Part 2.** Let z be m's partner in μ. He prefers w to z, so z does not have rank 0. Suppose z is outer. Then w is not outer, because the K-step is not a slide. So w is core, and (H) gives K = (m,w) < K, a contradiction. So z is core. The pair (m,z) is dissolved by the K-step, so it is formed again in the cycle. That step is not a slide because z is core, so (m,z) < K = (m,w). If w had rank ≥ 1, then rank w < rank z would both be nonzero letters of the interval N_m, and (m,w) < (m,z), a contradiction. So w has rank 0. ∎

**Theorem 12.** Let p = 3 and q ≥ 4, without refusals. If every head is 01 or 10, or if one head is 12 and the other two are 01, then every run settles from every start.

*Proof.* Suppose there is a cycle. If some man never changes his situation, Lemma 10 gives a cycle in a market with two men, contradicting Proposition 3. So every man changes his situation, and Lemma 11 applies with h = 2. Let K = (m,x), μ and z be as there: x is m's favourite, m is at z in μ, z is core for m, and (m,z) < (m,x). So the head of m is not 01. It is 10, with z of rank 1, or it is 12, with z of rank 1 or 2. In both cases the other two men have heads 01 or 10, so their core women are their two best women.

Right after the K-step m is at his favourite x. He stays there until he is dumped, and he is dumped at some time, because K is formed again in the cycle. Let a be the man who takes x from m at the first such time t*, and let b be the third man.

*Where a is in μ.* The woman x is not single just before t*. The core women of a are his two best, so he does not go from a core woman to an outer one. By (O), x is therefore core for a. So (a,x) is formed by a non-slide step, and (a,x) < K since a ≠ m. In μ the woman x accepts m, and a ≻_x m, so x accepts a. By (∗) (a,x) does not block μ. So a is in μ at a woman y he prefers to x. As x is core for a, x has rank 1 and y rank 0 for a. Clearly y ≠ x, and y ≠ z since z holds m.

*Where b is in μ.* At t* the man a goes to x, his second choice, so he has lost y after the K-step. He did not leave y voluntarily, and m was at x the whole time. So b took y from a at some step between the K-step and t*. As y was not single, y is core for b, as above. So (b,y) is formed by a non-slide step and (b,y) < K. In μ the woman y holds a, and b ≻_y a, so y accepts b. By (∗) b is in μ at a woman u he prefers to y. So u has rank 0 and y rank 1 for b. Before b could take y he had to lose u. From the K-step until b takes y, a stays at y and m stays at x, so nobody took u from b in this period. So b lost u in the K-step itself, that is, u = x.

So in μ: m is at z, a at y, b at x. Moreover

 a ≻_x m ≻_x b, b ≻_y a, b's two best women are x, y and a's two best women are y, x.

*The run after the K-step is now forced.*
1. After the K-step: m at x, a at y, b single, all other women single. The men m and a are at their favourites, so every blocking pair contains b. The woman x refuses b and y accepts him. The pairs (b,x), (b,y) precede all other pairs of b. So (b,y) is formed next.
2. Now m is at x, b at y, a single. The man m is at his favourite, and b prefers only x to y, who refuses him. So every blocking pair contains a. The woman y refuses a, x accepts him, and (a,x), (a,y) precede all other pairs of a. So (a,x) is formed next.
3. Now a is at x, b at y, m single, and all women except x and y are single, in particular z. The man a prefers only y to x, and y refuses him. The man b prefers only x to y, and x refuses him. So every blocking pair contains m. If z has rank 1 for m, then (m,z) is the first pair of m in P and it blocks, so it is formed next. If z has rank 2, then the head of m is 12. Let β be his woman of rank 1. We have (m,β) < (m,z) < K, so (m,β) does not block μ, although m prefers β to z. So β refuses m in μ and is held there by a man she prefers to m. As β ≠ x, we get β = y and a ≻_y m. Hence b ≻_y a ≻_y m, and β = y refuses m now. The pair (m,z) is the second pair of m in P and it blocks, so it is formed next.
4. Now m is at z, a at x, b at y. As before, a and b are in no blocking pair with a woman they prefer, since y refuses a and x refuses b. The women m prefers to z are x, who refuses him because a ≻_x m, and, if z has rank 2, y, who refuses him. So the matching is stable and the run stops. This contradicts the cycle. ∎

**Theorem 13.** If 4 ≤ p < q, there are no refusals, and every σ_g begins with 0,…,p−2, then every run settles from every start.

*Proof.* Suppose there is a counterexample, and take one with the smallest p. If some man never changes his situation in the cycle, use Lemma 10. If p ≥ 5, the smaller market is a counterexample with p − 1 ≥ 4 men, which contradicts the minimality of p. If p = 4, the smaller market has 3 men, at least 4 women and all heads 01, which is excluded by Theorem 12.

So every man changes his situation. The types are admissible, so Lemma 11 applies: rank 0 of m is listed after another letter of N_m = {0,…,h−1}. But these letters are listed in increasing order, a contradiction. ∎

## 8. Reduction lemmas for cycles

From now on all runs start from the empty matching. In Lemmas 14, 15 and 16 there are no refusals, and we say that a profile σ for (p,q) *cycles* if some rankings and some P with order types σ give, with E = M × W, a run from the empty matching that does not settle.

**Lemma 14 (extra man).** If a profile σ for (p,q) cycles, then (σ,τ) cycles for (p+1,q), for every τ ∈ S_q.

*Proof.* Take a cycling instance. Add a man whom every woman ranks last, with any ranking, and append his pairs at the end of P in the order prescribed by τ. The old run always has an old blocking pair, and all old pairs precede the new ones. So the new run is identical to the old one. ∎

For σ ∈ S_q and a set A of letters let σ|A be the *pattern* of σ on A: delete all letters outside A and replace the remaining ones by 0, 1, …, |A|−1 in an order-preserving way. Call A *valid* for σ if every letter outside A that σ lists before some letter of A is larger than max A. For example, {0,…,k−1} is always valid.

**Lemma 15 (restriction).** Let σ be a profile for (p,q) and 1 ≤ k ≤ q. For each man g let A_g be a valid set for σ_g with |A_g| = k. If the profile (σ_g|A_g)_g for (p,k) cycles, then σ cycles.

*Proof.* Take a cycling instance I for the restricted profile, with k *old* women. Add q − k new women, who rank the men arbitrarily. In the ranking of man g put his old women at the ranks in A_g, in the same order as in I, and the new women at the other ranks. Call a pair (g,e) with e new *late* if σ_g lists it after all of A_g, and *early* otherwise. By validity, if (g,e) is early, then e is worse for g than all old women. Build P as follows: take the order of I on the old pairs, insert each early pair immediately before the next old pair of the same man (early pairs with the same next old pair in the order given by σ_g), and put all late pairs after all these pairs, in an order that agrees with the types. Then the types are σ_g.

Follow the run from the empty matching and let ν be the set of old pairs in the current matching. We claim that ν always goes through the run of I, possibly with waiting times. This holds at the start. Suppose ν is a matching of the run of I and no late pair has been chosen so far. Then every man who holds a new woman holds her through an early pair, so he prefers all old women to her. So an old pair blocks the current matching if and only if it blocks ν in I. As I cycles, ν is not stable in I. So there is an old blocking pair, and no late pair is chosen, since late pairs come after all old pairs. If the chosen pair is early, its man g holds no old woman, because he would prefer her, so ν does not change. If the chosen pair is old, it is the P-first old blocking pair, so ν makes the step of I. In every case the claim persists, and there is always a blocking pair. So the run never settles. ∎

*Remark.* The proof does not claim that the waiting times are finite. If several new women are added at once, a man can move between them, and a new woman can be left, so the argument "new women only improve" is not available. It is not needed: an old pair blocks at every moment, and this alone keeps the run from settling.

**Lemma 16 (extra couple).** Let σ be a profile for (n,n), n ≥ 2. Let m* be one of the men, and let r_g ∈ {0,…,n−1} be chosen for every other man g. If the profile (σ_g|({0,…,n−1}∖{r_g}))_{g≠m*} for (n−1,n−1) cycles, then σ cycles.

*Proof.* Take a cycling instance I of the smaller profile. Add m* and a woman w* who rank each other first. Complete the ranking of m* and the ranking of w* arbitrarily, and let every other woman rank m* anywhere. Insert w* into the ranking of each old man g at rank r_g, and insert (g,w*) into P so that the type of g becomes σ_g. Put all pairs of m* before all other pairs, in the order prescribed by σ_{m*}.

While m* is not matched with w*, the pair (m*,w*) blocks, so the P-first blocking pair is one of m*'s pairs. Each such step strictly improves m*. So after at most n steps he is matched with w*, and everybody else is single. From then on neither m* nor w* is in a blocking pair, and the other agents follow the run of I from the empty matching. ∎

**Lemma 17 (isolating a submarket).** Let σ be a profile for (p,q), let M₀ be a set of k men and 1 ≤ l ≤ q. For each g ∈ M₀ let A_g be any set of l letters. If the profile (σ_g|A_g)_{g∈M₀} for (k,l) cycles, then σ does not settle with refusals from the empty matching.

*Proof.* Take a cycling instance I without refusals for the restricted profile, with l *old* women, and add q − l new women. In the ranking of g ∈ M₀ put his old women at the ranks in A_g, in the same order as in I, and the new women at the other ranks. All other rankings are arbitrary. Let E be the set of pairs (g,v) with g ∈ M₀ and v old. Start with the order of I on E. For each g ∈ M₀ insert his remaining pairs so that his type becomes σ_g, and add the pairs of the other men at the end in the order given by their types. Pairs outside E are never formed, so the run is that of I. ∎

**Lemma 18 (blocked women).** Let a market I be given (with a set E of acceptable pairs and an order P of E) whose run from the empty matching does not settle. For each man g of I let s_g be a word, and suppose that the short type of g in I is the pattern of s_g on some set A_g of letters. Let t be a word of length at least 1. Then there is a market in which the short type of each man g of I is s_g, every other man has short type t, and the run from the empty matching does not settle.

*Proof.* Let N be the maximum of the lengths of t and of all s_g. Add women b₁,…,b_N and men c₁,…,c_N. The man c_i has as many acceptable women as t has letters, namely b_i, b_{i+1}, … in this order of preference (indices modulo N). For each man g of I extend his list to the length of s_g: his women in I take the ranks in A_g, in the old order, and distinct women among b₁,…,b_N take the other ranks. Each b_i ranks c_i first and all other men in any order. In P list first the pairs of c₁, then those of c₂, and so on up to c_N, each man's pairs in the order given by t. Then list the pairs of the men of I: take the order of I and insert the new pairs so that the short type of g becomes s_g.

Consider the run from the empty matching. As long as c₁ is not matched to b₁, the pair (c₁,b₁) blocks, so the P-first blocking pair is a pair of c₁. Each such step improves c₁ and no other man moves, so after finitely many steps c₁ and b₁ are matched. They are each other's favourites, so they stay together and are in no blocking pair. Then the same happens with c₂ and b₂ (b₁ refuses c₂), and so on. Once all pairs (c_i,b_i) are formed, all b_i refuse everybody else, and the men and women of I are all single. From then on the run is the run of I from the empty matching. ∎

## 9. Necessity in Theorem I

We show that every unlisted profile cycles (without refusals).

### 9.1 The certificates

In the tables below, men and women are numbered from 0. The columns give the types, the men's lists (best first), the women's rank vectors (entry i is the rank of man i), and P as the sequence of men whose next pair is listed: the j-th listed pair of man i is the pair with his woman whose rank is the j-th letter of σ_i. Each row can be checked by following one run. The external script does this for all rows.

**Lemma 19.** Every unlisted profile for (3,3) cycles.

*Proof.* Up to permuting the men there are 56 profiles. Five are listed: (012,012,012), (012,012,102), (012,102,102), (102,102,102), (012,012,120). The following 51 instances, one for each other profile, do not settle from the empty matching.

| types | men's lists | women's rank vectors | P |
|---|---|---|---|
| 012 012 021 | 021 201 012 | 102 021 120 | 212100210 |
| 012 012 201 | 012 102 120 | 201 012 102 | 022102110 |
| 012 012 210 | 210 120 102 | 012 021 210 | 021002211 |
| 012 021 021 | 201 021 012 | 012 021 201 | 200210211 |
| 012 021 102 | 102 120 012 | 201 120 021 | 100101222 |
| 012 021 120 | 201 012 210 | 120 012 201 | 200121210 |
| 012 021 201 | 021 210 210 | 201 210 012 | 221011002 |
| 012 021 210 | 201 012 210 | 120 210 201 | 102122001 |
| 012 102 120 | 210 102 012 | 201 012 120 | 000222111 |
| 012 102 201 | 102 210 102 | 102 102 120 | 122201010 |
| 012 102 210 | 210 102 102 | 120 012 201 | 100202211 |
| 012 120 120 | 210 012 201 | 210 120 201 | 100112022 |
| 012 120 201 | 012 210 021 | 201 120 120 | 121020021 |
| 012 120 210 | 210 021 102 | 201 102 210 | 012212001 |
| 012 201 201 | 201 120 012 | 012 120 201 | 022021011 |
| 012 201 210 | 012 012 120 | 210 012 210 | 210220011 |
| 012 210 210 | 012 210 120 | 201 021 210 | 021101022 |
| 021 021 021 | 102 201 102 | 021 102 120 | 121002102 |
| 021 021 102 | 210 201 120 | 201 102 210 | 221120001 |
| 021 021 120 | 021 210 021 | 102 012 021 | 122200011 |
| 021 021 201 | 210 201 120 | 210 102 210 | 021221001 |
| 021 021 210 | 102 210 102 | 120 201 120 | 021021120 |
| 021 102 102 | 201 021 120 | 201 021 210 | 000122211 |
| 021 102 120 | 021 201 102 | 210 021 012 | 002121120 |
| 021 102 201 | 021 102 102 | 201 012 012 | 022111200 |
| 021 102 210 | 012 102 120 | 210 210 012 | 200120121 |
| 021 120 120 | 120 201 201 | 021 102 012 | 100210212 |
| 021 120 201 | 210 102 201 | 012 102 201 | 102221001 |
| 021 120 210 | 012 201 201 | 210 021 012 | 021221100 |
| 021 201 201 | 012 201 012 | 201 102 012 | 022010211 |
| 021 201 210 | 201 102 210 | 201 021 102 | 002110212 |
| 021 210 210 | 210 120 102 | 012 201 120 | 020021121 |
| 102 102 120 | 120 102 201 | 012 120 021 | 212120100 |
| 102 102 201 | 201 201 012 | 201 120 120 | 112210200 |
| 102 102 210 | 210 102 102 | 021 012 120 | 120022110 |
| 102 120 120 | 102 120 201 | 102 210 201 | 200221101 |
| 102 120 201 | 120 021 201 | 201 210 021 | 120022110 |
| 102 120 210 | 012 201 120 | 120 201 201 | 100022211 |
| 102 201 201 | 201 120 012 | 102 210 210 | 002201121 |
| 102 201 210 | 102 021 210 | 021 102 210 | 110200122 |
| 102 210 210 | 012 120 210 | 201 120 210 | 110102220 |
| 120 120 120 | 201 120 012 | 201 012 120 | 221100021 |
| 120 120 201 | 210 102 210 | 120 201 102 | 102212001 |
| 120 120 210 | 210 021 102 | 201 201 120 | 002120211 |
| 120 201 201 | 021 210 012 | 102 201 210 | 022001121 |
| 120 201 210 | 201 021 210 | 210 012 210 | 021120012 |
| 120 210 210 | 102 012 201 | 210 012 102 | 022210110 |
| 201 201 201 | 210 021 012 | 012 201 201 | 121010022 |
| 201 201 210 | 012 210 201 | 102 021 021 | 122100021 |
| 201 210 210 | 021 102 201 | 210 021 021 | 010011222 |
| 210 210 210 | 210 201 120 | 210 201 120 | 020211120 |

∎

**Lemma 20.** Let σ = (σ_0,σ_1,1302) be a profile for (3,4) with σ_0, σ_1 ∈ {0123, 0132}. Then σ cycles.

*Proof.* Consider

| types | men's lists | women's rank vectors | P |
|---|---|---|---|
| 0123 0123 1302 | 1023 2103 0132 | 012 102 120 210 | 111120000222 |

So P = (1,2),(1,1),(1,0),(1,3),(2,1),(0,1),(0,0),(0,2),(0,3),(2,2),(2,0),(2,3). The run from the empty matching is as follows ("–" means single).

| step | pair formed | man 0 at | man 1 at | man 2 at |
|---|---|---|---|---|
| 1 | (1,2) | – | 2 | – |
| 2 | (2,1) | – | 2 | 1 |
| 3 | (0,1) | 1 | 2 | – |
| 4 | (2,2) | 1 | – | 2 |
| 5 | (1,1) | – | 1 | 2 |
| 6 | (0,0) | 0 | 1 | 2 |
| 7 | (2,3) | 0 | 1 | 3 |
| 8 | (1,2) | 0 | 2 | 3 |
| 9 | (2,1) | 0 | 2 | 1 |
| 10 | (0,1) | 1 | 2 | – |

The matching after step 10 is the one after step 3, so the run cycles. In this run man 0 and man 1 are always single or at one of their two best women. All pairs are acceptable throughout. The two worst women are 2 and 3 for man 0, and 0 and 3 for man 1. When one of these two men is single, he prefers both of his two worst women to his situation. When he is at one of his two best women, both of his two worst women are still acceptable to him, but neither would improve his situation. After step 3, for example, man 0 is at woman 1 and would not move to woman 2 or 3. In both cases the answer does not depend on the order in which he ranks his two worst women. So this order never decides whether a pair blocks a matching of the run. Exchange these two women in the ranking of man 0, or of man 1, or of both, and keep P as an order on pairs. Then the same pairs block at every step, the run stays the same, and the type of the man concerned becomes 0132. ∎

**Lemma 21.** Each of the following six profiles for (4,4) cycles.

| types | men's lists | women's rank vectors | P |
|---|---|---|---|
| 0123 0123 0123 1023 | 2130 3021 3201 0123 | 3201 2310 3120 0132 | 0212112200331303 |
| 0123 0123 0123 1203 | 2031 0321 2013 0213 | 0231 0132 1032 2103 | 2302010112231033 |
| 0123 0123 0123 1230 | 0123 0312 2301 3012 | 2103 1320 0132 1032 | 2322101001130323 |
| 0123 0123 1023 1023 | 3012 1203 1320 3210 | 3012 0312 2130 3102 | 1000213201312323 |
| 0123 1023 1023 1023 | 0321 2130 1320 2031 | 3201 3012 1203 1203 | 0303022121303121 |
| 1023 1023 1023 1023 | 2103 3102 1032 1230 | 1023 3021 1230 0321 | 0221210123030331 |

*Proof.* Follow the six runs from the empty matching. ∎

*Remark (other certificates).* The tables above can be replaced by fewer markets, at the price of more runs. With four fixed choices of the rankings and of the sequence of men in P one gets a cycle for all 51 profiles of Lemma 19, and with seven such choices for all 17,549 profiles for (4,4) with a type other than 0123 (up to permuting the men). But the run depends on the profile, so each profile still needs its own run. The external script contains these eleven markets and makes all these runs with a second simulator. The proof does not use them.

The certificate of Lemma 20 cannot be obtained from (3,3) by Lemma 15. The valid 3-sets for 1302 are {0,1,2} and {0,1,3}, with patterns 102 and 120, and for 0123 and 0132 every valid 3-set gives the pattern 012. So the restricted profile is (012,012,102) or (012,012,120), which is listed.

### 9.2 q = 3, p ≥ 4

Let σ be unlisted. Then some three men form an unlisted profile for (3,3):
- if some type is not in {012,102,120}, take this man and any two others;
- otherwise 120 occurs, since σ is unlisted, and a second man has type 120 or 102. Take these two men and any third.

This profile cycles by Lemma 19, and p − 3 applications of Lemma 14 show that σ cycles.

### 9.3 p = 3, q ≥ 4

Call 01, 10 and 12 *good* heads, and call the patterns 021, 201 and 210 *bad*. A profile for (3,3) that contains a bad pattern is unlisted.

**Lemma 22.** Let q ≥ 4 and let σ ∈ S_q have a head that is not good. Then one of the following holds.
 (i) There is a valid 3-set A for σ whose pattern σ|A is bad.
 (ii) σ begins with 1, t where t ≥ 3, and if e is the first letter of {2,…,t−1} listed by σ, then σ lists 0 before e. In this case {0,1,t} is valid with pattern 120, and {0,1,e,t} is valid with pattern 1302.

*Proof.* Let σ begin with s, t.
- *s = 0.* Then t ≥ 2. Let e be the first letter of {1,…,t−1} listed by σ, and A = {0,e,t}. The letters listed before e and not in A are larger than t. So A is valid, and its pattern is 021.
- *s ≥ 2.* Let e, f be the first two letters of {0,…,s−1} listed by σ, and A = {s,e,f}. The letters listed before f and not in A are larger than s. So A is valid, and its pattern is 201 or 210.
- *s = 1.* Then t ≥ 3, because the heads 10 and 12 are good. Let e be the first letter of {2,…,t−1} listed by σ. If σ lists e before 0, put A = {1,e,t}. The letters listed before e and not in A are larger than t (0 comes later), so A is valid, and its pattern is 021. If σ lists 0 before e, then the letters listed before e and not in {0,1,t} are larger than t. So {0,1,t} and {0,1,e,t} are valid. The order of listing is 1, t, 0, e with 0 < 1 < e < t, so the patterns are 120 and 1302. ∎

Now let σ = (σ_1,σ_2,σ_3) be unlisted, p = 3, q ≥ 4. We apply Lemma 15. For a man for whom no other set is specified we use {0,1,2}, which is valid.

*Case 1: some man satisfies (i) of Lemma 22.* Use the set A from (i) for him. The restricted profile for (3,3) contains a bad pattern, so it is unlisted. It cycles by Lemma 19, and σ cycles by Lemma 15.

*Case 2: Case 1 does not hold and all heads are good.* As σ is unlisted, some head is 12 and another head is 12 or 10. The set {0,1,2} gives the patterns 120 for head 12, 102 for head 10, and 012 for head 01. So the restricted profile contains 120 together with 120 or 102. It is unlisted, and σ cycles by Lemmas 19 and 15.

*Case 3: Case 1 does not hold and some man c has a head that is not good.* Then (ii) holds for c. Let g be another man.
- If the head of g is not good, then (ii) holds for g too. Use {0,1,t} for c and the corresponding set for g. The restricted profile contains 120 twice.
- If the head of g is 12 or 10, use {0,1,t} for c and {0,1,2} for g. The restricted profile contains 120 together with 120 or 102.

In both situations the restricted profile is unlisted, and σ cycles by Lemmas 19 and 15. There remains the case that both other men have head 01. Use {0,1,e,t} for c and {0,1,2,3} for the two others. Their patterns are 1302 for c and 0123 or 0132 for the others. This profile for (3,4) cycles by Lemma 20, after permuting the men. So σ cycles by Lemma 15.

### 9.4 p = q = n ≥ 4

We show by induction on n that every profile with some σ_m ≠ id cycles.

*n = 4.* Suppose first that some σ_m lists i before j with i > j ≥ 1. Let r be the letter of {1,2,3} other than i and j. The pattern of σ_m on {0,i,j} lists 2 before 1, so it is bad. Apply Lemma 16 with any man m* ≠ m, r_m = r, and arbitrary r_g for the two others. The smaller profile is unlisted, so it cycles by Lemma 19, and σ cycles.

Otherwise every type lists 1, 2, 3 in this order, so all types lie in {0123, 1023, 1203, 1230}. Deleting the letter 3 from 1203, deleting the letter 2 from 1230, and deleting the letter 3 from 1023 gives the patterns 120, 120 and 102. Suppose some man has type 1203 or 1230 and a second man does not have type 0123. Apply Lemma 16 with m* one of the two other men and with these deletions for the two men in question. The smaller profile contains 120 together with 120 or 102. So it is unlisted and cycles by Lemma 19, and σ cycles.

What remains, up to permuting the men, is one man of type 1203 or 1230 and three of type 0123, or all types in {0123,1023} with at least one 1023. These are the six profiles of Lemma 21.

*n ≥ 5.* Let σ_m list i before j with i > j. Choose m* ≠ m, choose r_m ∉ {i,j}, and choose the other r_g arbitrarily. The pattern of σ_m still lists a larger letter before a smaller one. So the smaller profile has a type that is not the identity, and it cycles by induction. By Lemma 16 σ cycles.

### 9.5 min(p,q) ≥ 4, p ≠ q

*p > q.* Here h = q, so some σ_m is not the identity. Choose q men including m. Their profile for (q,q) cycles by 9.4, and p − q applications of Lemma 14 show that σ cycles.

*p < q.* Here h = p − 1, and some σ_m does not begin with 0,1,…,p−2. For every man g ≠ m let A_g = {0,…,p−1}. If the pattern of σ_m on {0,…,p−1} is not the identity, let A_m = {0,…,p−1}. Otherwise σ_m lists 0,1,…,p−1 in this order. As σ_m does not begin with 0,…,p−2, it lists some letter ≥ p before p−2. Let j be the smallest such letter, and A_m = {0,…,p−2,j}. The last letter of A_m listed by σ_m is p−2. The letters listed before p−2 and not in A_m are ≥ p, since p−1 comes after p−2, and so they are larger than j by the choice of j. So A_m is valid. The pattern of σ_m on A_m lists p−1 (which stands for j) before p−2, so it is not the identity. In both cases the restricted profile for (p,p) has a type that is not the identity and cycles by 9.4. By Lemma 15 σ cycles.

## 10. Necessity in Theorem II

Let σ violate condition (A′3) or (B′3). We show that σ does not settle with refusals from the empty matching.

*min(p,q) ≥ 4.* Some σ_m is not an identity, so it lists some j before some i < j. Let M₀ consist of m and three other men. Let A_m be a set of four letters that contains i and j, and let A_g be any set of four letters for the other g ∈ M₀. The pattern of σ_m on A_m is not the identity. So the restricted profile for (4,4) cycles by 9.4, and Lemma 17 applies.

*min(p,q) = 3.* By Lemmas 17 and 19 it suffices to find three men and sets A_g of three letters for them such that the profile of the patterns for (3,3) is unlisted.

- Suppose some σ_m is not almost increasing. Then it lists some j before some i with j > i ≥ 1. The pattern of σ_m on {0,i,j} lists 2 before 1, so it is 021, 201 or 210. Take any two other men and any sets for them.
- Otherwise all words are almost increasing, at least two delays are positive, and one of them, say that of m, is at least 2. Let g be another man with positive delay. On {0,1,2} the pattern of σ_m is 120, and that of σ_g is 102 or 120. Take these two men with the set {0,1,2}, and any third man.

In both cases the profile of the patterns is unlisted: a listed profile for (3,3) contains only the words 012, 102 and 120, and if it contains 120, its other two words are 012. ∎

## 11. Necessity in Theorem III

**Lemma 23.** For each of the six words w ∈ S₃ there is a market in which one man has short type w, all other men have short type 10, and the run from the empty matching cycles.

*Proof.* Consider the following six markets. The columns are as in 9.1; "men's lists" contains only the acceptable women, and P lists only acceptable pairs. (Entries of a rank vector that belong to men who are not acceptable play no role.) The last column is the sequence of pairs (man, woman) formed from the empty matching, up to the first repetition.

| short types | men's lists | women's rank vectors | P | pairs formed |
|---|---|---|---|---|
| 021 10 10 | 021 10 10 | 120 012 102 | 2001201 | (2,0) (0,1) (0,2) (2,1) (0,0) (1,1) (2,0) (0,1) |
| 201 10 10 | 102 21 12 | 012 201 012 | 0112002 | (0,2) (1,1) (0,0) (1,2) (0,1) (2,1) (0,2) (1,1) |
| 210 10 10 | 120 21 01 | 021 210 102 | 0200211 | (0,0) (2,1) (0,2) (2,0) (0,1) (1,1) (0,0) (2,1) |
| 120 10 10 | 210 01 12 | 012 201 120 | 1001022 | (1,1) (0,0) (0,2) (1,0) (2,2) (0,1) (2,1) (0,0) (1,1) |
| 102 10 10 10 | 102 23 20 31 | 3021 3201 1230 2031 | 300022311 | (3,1) (0,0) (2,0) (0,2) (3,3) (0,1) (2,2) (1,3) (3,1) (0,0) (1,2) (2,0) (0,2) |
| 012 10 10 10 | 213 31 02 10 | 1230 3012 1203 0123 | 100022133 | (1,1) (0,2) (2,2) (0,3) (2,0) (0,2) (1,3) (3,0) (2,2) (0,1) (3,1) (0,3) (1,1) |

In the first three rows the matching after step 8 equals the one after step 2. In the fourth row the matching after step 9 equals the one after step 2. In the last two rows the matching after step 13 equals the one after step 4. So all six runs cycle. As an example, here is the last row in full. The order P is (1,1), (0,2), (0,1), (0,3), (2,2), (2,0), (1,3), (3,0), (3,1), so man 0 has his three pairs listed in his own preference order 2, 1, 3.

| step | pair formed | man 0 at | man 1 at | man 2 at | man 3 at |
|---|---|---|---|---|---|
| 1 | (1,1) | – | 1 | – | – |
| 2 | (0,2) | 2 | 1 | – | – |
| 3 | (2,2) | – | 1 | 2 | – |
| 4 | (0,3) | 3 | 1 | 2 | – |
| 5 | (2,0) | 3 | 1 | 0 | – |
| 6 | (0,2) | 2 | 1 | 0 | – |
| 7 | (1,3) | 2 | 3 | 0 | – |
| 8 | (3,0) | 2 | 3 | – | 0 |
| 9 | (2,2) | – | 3 | 2 | 0 |
| 10 | (0,1) | 1 | 3 | 2 | 0 |
| 11 | (3,1) | – | 3 | 2 | 1 |
| 12 | (0,3) | 3 | – | 2 | 1 |
| 13 | (1,1) | 3 | 1 | 2 | – |

∎

*Remark.* For the words 012 and 102 the size 4 × 4 is the smallest possible. If p ≤ 3 or q ≤ 3, put the unacceptable women of each man at the end of his ranking and of his part of P. Then the types are 012… or 102… with delays 0 or 1, and the run settles by Theorem II (B′), (C′).

**Necessity.** Let s be a word of length at least 3 and t a word that is not an identity. Take any three letters of s and let w ∈ S₃ be the pattern of s on them. Let i < j be letters such that t lists j before i; the pattern of t on {i,j} is 10. Apply Lemma 18 to the market of Lemma 23 for w, with s_g = s for the man of type w and s_g = t for all others. This gives a market in which all short types are s or t and whose run from the empty matching cycles. If a set Σ violates condition 3 of Theorem III, it contains a word t that is not an identity and a word s of length at least 3 (possibly s = t). So condition 1 fails for Σ. ∎

## 12. Why the threshold in Theorem I is p − 1

This section is an explanation. It is not used in the proof, and it does not by itself prove that runs settle.

**Observation 24.** Consider a market without refusals. Let p ≤ q, and let P list the p − 1 best women of a man m (in any order) before his other pairs. Suppose that a step of some run forms (m,w), where w is not one of his p − 1 best women. Then w was single just before the step, no man is displaced, and right after the step every man is matched.

*Proof.* Since m accepts w, he prefers w to his situation just before the step. So he also prefers each of his p − 1 best women to it. Their pairs with m precede (m,w) in P, and (m,w) is the P-first blocking pair, so none of them blocks. Hence each of these p − 1 women is matched, to a man other than m, whom she prefers to m. There are only p − 1 other men, so each of them holds exactly one of these women. Therefore w, who is not one of them, was single. Forming (m,w) displaces nobody, and afterwards all p men are matched. ∎

So a man turns to the tail of his list only when all other men hold his top p − 1 women, and such a step never dumps anybody. A tail step can therefore not pass a displacement on to another man, and this is why the order inside the tail is free when there are no refusals (the proof is Lemma 11 and Theorem 13). With only his top p − 2 women protected the counting fails: the other p − 1 men can hold these p − 2 women and also w. This is what happens in the third example of `target.md`, with p = 4, q = 5 and types (01324, 01234, 01234, 01234):

| step | pair formed | man 0 at | man 1 at | man 2 at | man 3 at |
|---|---|---|---|---|---|
| 1 | (1,3) | – | 3 | – | – |
| 2 | (0,0) | 0 | 3 | – | – |
| 3 | (3,2) | 0 | 3 | – | 2 |
| 4 | (2,0) | – | 3 | 0 | 2 |
| 5 | (0,2) | 2 | 3 | 0 | – |
| 6 | (3,0) | 2 | 3 | – | 0 |
| 7 | (0,1) | 1 | 3 | – | 0 |
| 8 | (3,2) | 1 | 3 | – | 2 |
| 9 | (0,0) | 0 | 3 | – | 2 |

The matching after step 9 is the one after step 3. In step 5 man 0 takes his choice of rank 3 (woman 2) and displaces man 3, although his choice of rank 2 (woman 1) is free: P lists rank 3 before rank 2.

**An unlisted profile does not force a cycle.** If all women rank the men in the same way, every run settles from every start, whatever P is. Number the men by the women's common ranking, best first. Man 1 is never dumped, so he only improves and moves finitely often. After the last moves of men 1, …, k−1, man k can be dumped only by a man whom the women rank higher, and none of these moves any more; so he too moves finitely often. This is why the theorem speaks about profiles, for all rankings and all P, and not about single markets.

**Why refusals destroy the free tail.** With refusals the count in Observation 24 fails: a woman among the p − 1 best of m may be free and still refuse him. Then a rank in the tail takes over the role of a rank in the head. In the refusal example of `target.md` woman 3 refuses everybody, and the type 0132 of man 2 acts on the other three women like 021.

## 13. Conclusion

**Theorem II.** The theorem is about p ≥ 1 and q ≥ 1. So (C′) concerns the sizes with min(p,q) equal to 1 or 2, and it is Proposition 3. In (A′) and (B′), condition 3 implies condition 2: for (A′) by Corollary 5, for (B′) by Theorem 6 if p = 3 and by Theorem 8 if q = 3 (for q = 3 the almost increasing words are 012, 102, 120, with delays 0, 1, 2). Condition 2 implies condition 1 trivially, and condition 1 implies condition 3 by Section 10.

**Theorem I.** Here too p ≥ 1 and q ≥ 1. So (C) concerns the same sizes as (C′), and it is the special case of (C′) with E = M × W. Condition 3 implies condition 2:

- *min(p,q) ≥ 4, p ≥ q.* Then h = q if p > q, and h = q − 1 if p = q. A permutation of 0,…,q−1 that begins with 0,…,q−2 is the identity. So all types are identities, and Corollary 5 applies.
- *4 ≤ p < q.* Theorem 13.
- *q = 3.* The heads 01, 10, 12 belong to the types 012, 102, 120, and Theorem 8 applies.
- *p = 3, q ≥ 4.* Theorem 12.

Condition 2 implies condition 1 trivially, and condition 1 implies condition 3 by Section 9.

**Theorem III.** Condition 3 implies condition 2 by Corollary 5 and Theorem 9 (men with empty lists never move and can be ignored). Condition 2 implies condition 1 trivially, and condition 1 implies condition 3 by Section 11, which also proves the last statement. ∎

**What the failure of a condition means.** Fix p, q, a class R of markets with p men and q women, and a profile σ. Consider the guarantee that for every market in R and every P with within-man order types σ the run from the empty matching settles. If it fails, then for some market in R and some such P this run never reaches a stable matching. The run is deterministic and there are only finitely many matchings, so it repeats a matching and cycles forever. Conversely, a run that cycles forever never reaches a stable matching, because a run stops there. So one such cycle disproves the guarantee. Nothing is said about the other markets in R.

Let min(p,q) ≥ 3. If R is the class of all markets of this size without refusals, the guarantee is condition 1 of Theorem I, (A) or (B), so it fails if and only if σ violates condition 3 there. If R is the class of all markets of this size, the guarantee is condition 1 of Theorem II, (A′) or (B′), and it fails if and only if σ violates condition 3 there.

In Theorem III no profile is fixed, since the short types depend on the market and on P together. Suppose that Σ violates condition 3. Then some word t in Σ is not an identity, and some word s in Σ has length at least 3, where s = t is possible. By Section 11 there are a market and an order P in which every short type is s or t and the run from the empty matching cycles. This is a Σ-market with the cycle that is claimed.

**The consequences in `target.md`.**
1. If p ≥ q ≥ 4, both conditions say that all types are identities. If q = 3 ≤ p, both say that all types are 012 or 102, or one is 120 and all others are 012. If 3 ≤ p < q, every II-listed profile is listed, because settling with refusals implies settling without. The converse fails: the profile in which every man has type 0 1 … (q−3) (q−1) (q−2) is listed (for p = 3 the head is 01, and for p ≥ 4 the first p − 1 ≤ q − 2 letters are in order), but it is not almost increasing. The same holds if only one man has this type and the others have identity types. For p = 4, q = 5 this type is 01243.
2. This is the case p = q of Theorem I.
3. In (A) each man has (q−h)! types beginning with 0 through h−1 in order, independently, because the other q − h letters may come in any order; for p ≥ q this is one type, the identity. In (B) with p = 3 there are 2³ choices of heads in {01,10}³ and 3 choices with one head 12 and two heads 01, and each head has (q−2)! continuations. In (B) with q = 3 ≤ p there are 2^p profiles in {012,102}^p and p with exactly one 120. In (B′) there are 2^p profiles with all delays at most 1, and p(q−2) with one delay in {2,…,q−1} and all others 0. Up to permuting the men these are p + 1 and q − 2, together p + q − 1. For (p,q) = (3,4) Theorem I gives C(2t+2,3) + t·C(t+1,2) = 20 + 6 = 26 profiles up to permuting the men, with t = (q−2)! = 2, and Theorem II gives 6.
4. The first statement is Theorem 9. The second is Lemma 23 with w = 012.

## 14. What is proved and what is computed

The theorems rest on the written proof. Its only computational input is Lemmas 19, 21 and 23: existence statements that rest on 51 + 6 + 6 = 63 explicit runs, each of which can be followed by hand. Lemma 20 is checked by hand above. The remaining computations are support, not part of the proof.

The external script replays all tabulated runs and the examples. For necessity it carries out the reductions of Sections 9, 10 and 11 explicitly. It builds the resulting instance, confirms its order types and follows its run to a repeated matching. It does this
- for Theorem I, for every unlisted profile at 3×3, 3×4, 4×3 and 4×4 (up to permuting the men) and for random ones at larger sizes;
- for Theorem II, for every violating profile at 3×3, 3×4 and 4×3 (up to permuting the men) and for random ones at 4×4 and larger sizes;
- for Theorem III, for random words s and t of length at most 6.

Here "up to permuting the men" means that the program takes one profile from each class of profiles that differ only by a renaming of the men. For Theorem II these are 51, 2594 and 120 profiles at 3×3, 3×4 and 4×3, and they stand for all 216 − 11 = 205, 13824 − 14 = 13810 and 1296 − 20 = 1276 violating profiles. For example, (012,012,021) stands also for (021,012,012). This loses nothing. Let π be a permutation of the men, and give the ranking and the type of each man g to the man π(g), the rank of g for each woman to π(g), and replace each pair (g,w) in E and in P by (π(g),w). Then a pair blocks a matching if and only if the renamed pair blocks the renamed matching, and P lists the renamed pairs in the same order. So the run from the empty matching is the renamed run, and it cycles if and only if the old one does. The conditions of Theorems I and II do not depend on the names of the men either.

It also makes the runs of the remark in Section 9.1, which give the cycles for (3,3) and (4,4) a second time.

For sufficiency the evidence depends on the size.
- *Theorem I at (3,3), (4,3) and (3,4): exhaustive.* The external program, run by the external script, decides for all rankings (up to renaming women, and men of equal type), all P and all starts whether a cycle exists. It found none for all 5, 6 and 26 listed profiles, and it does find cycles on four unlisted controls. The output is `exact_results.txt`.
- *Theorem II at (3,3), (4,3) and (3,4): exhaustive.* The external program, run by the external script, searches in the normal form of Lemma 2 for a cycle, over all rankings, all E, all P and all starts, branching on acceptability, on the women's comparisons and on P only when a step depends on them. It decided all 56 + 126 + 2600 profiles (up to permuting the men). Exactly 5 + 6 + 6 have no cycle, and these are the II-listed ones. The output is `exact_refusals_results.txt`.
- *Theorem I (C), that is, Proposition 3 without refusals.* For 1 ≤ n ≤ 2 the external script follows the runs of all n × n markets without refusals, for all rankings, all P and all starts. At 2×3, 3×2, 2×4, 4×2, 2×5 and 5×2 it takes random types and random rankings, again without refusals, and decides over all P and all starts. No cycle was found. For Proposition 3 with refusals it makes no separate computation.
- *Theorem III.* The external script decides all markets at 3 × 3 in which every list has length 2 (up to symmetry) and random ones up to 5 × 5, over all P and all starts, and follows random runs up to 9 × 9. No cycle was found.
- *Other sizes: samples only.* In particular no exhaustive search was made for min(p,q) ≥ 4. There sufficiency rests on Corollary 5 and Theorem 13.
