"""Replays every cycle printed in the paper and writes its tables.

A row is: words | men's lists, best first | women's rank vectors | P.
The last entry is the sequence of men whose next pair is listed. The
j-th listed pair of a man is the one with the woman whose rank for him
is the j-th letter of his word. A list holds the acceptable women only.
"""

from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial

from ouropen_emit import Emitter

THREE = """
012 012 021 | 021 201 012 | 102 021 120 | 212100210
012 012 201 | 012 102 120 | 201 012 102 | 022102110
012 012 210 | 210 120 102 | 012 021 210 | 021002211
012 021 021 | 201 021 012 | 012 021 201 | 200210211
012 021 102 | 102 120 012 | 201 120 021 | 100101222
012 021 120 | 201 012 210 | 120 012 201 | 200121210
012 021 201 | 021 210 210 | 201 210 012 | 221011002
012 021 210 | 201 012 210 | 120 210 201 | 102122001
012 102 120 | 210 102 012 | 201 012 120 | 000222111
012 102 201 | 102 210 102 | 102 102 120 | 122201010
012 102 210 | 210 102 102 | 120 012 201 | 100202211
012 120 120 | 210 012 201 | 210 120 201 | 100112022
012 120 201 | 012 210 021 | 201 120 120 | 121020021
012 120 210 | 210 021 102 | 201 102 210 | 012212001
012 201 201 | 201 120 012 | 012 120 201 | 022021011
012 201 210 | 012 012 120 | 210 012 210 | 210220011
012 210 210 | 012 210 120 | 201 021 210 | 021101022
021 021 021 | 102 201 102 | 021 102 120 | 121002102
021 021 102 | 210 201 120 | 201 102 210 | 221120001
021 021 120 | 021 210 021 | 102 012 021 | 122200011
021 021 201 | 210 201 120 | 210 102 210 | 021221001
021 021 210 | 102 210 102 | 120 201 120 | 021021120
021 102 102 | 201 021 120 | 201 021 210 | 000122211
021 102 120 | 021 201 102 | 210 021 012 | 002121120
021 102 201 | 021 102 102 | 201 012 012 | 022111200
021 102 210 | 012 102 120 | 210 210 012 | 200120121
021 120 120 | 120 201 201 | 021 102 012 | 100210212
021 120 201 | 210 102 201 | 012 102 201 | 102221001
021 120 210 | 012 201 201 | 210 021 012 | 021221100
021 201 201 | 012 201 012 | 201 102 012 | 022010211
021 201 210 | 201 102 210 | 201 021 102 | 002110212
021 210 210 | 210 120 102 | 012 201 120 | 020021121
102 102 120 | 120 102 201 | 012 120 021 | 212120100
102 102 201 | 201 201 012 | 201 120 120 | 112210200
102 102 210 | 210 102 102 | 021 012 120 | 120022110
102 120 120 | 102 120 201 | 102 210 201 | 200221101
102 120 201 | 120 021 201 | 201 210 021 | 120022110
102 120 210 | 012 201 120 | 120 201 201 | 100022211
102 201 201 | 201 120 012 | 102 210 210 | 002201121
102 201 210 | 102 021 210 | 021 102 210 | 110200122
102 210 210 | 012 120 210 | 201 120 210 | 110102220
120 120 120 | 201 120 012 | 201 012 120 | 221100021
120 120 201 | 210 102 210 | 120 201 102 | 102212001
120 120 210 | 210 021 102 | 201 201 120 | 002120211
120 201 201 | 021 210 012 | 102 201 210 | 022001121
120 201 210 | 201 021 210 | 210 012 210 | 021120012
120 210 210 | 102 012 201 | 210 012 102 | 022210110
201 201 201 | 210 021 012 | 012 201 201 | 121010022
201 201 210 | 012 210 201 | 102 021 021 | 122100021
201 210 210 | 021 102 201 | 210 021 021 | 010011222
210 210 210 | 210 201 120 | 210 201 120 | 020211120
"""

FOUR = """
0123 0123 1302 | 1023 2103 0132 | 012 102 120 210 | 111120000222
0123 0123 0123 1023 | 2130 3021 3201 0123 | 3201 2310 3120 0132 | 0212112200331303
0123 0123 0123 1203 | 2031 0321 2013 0213 | 0231 0132 1032 2103 | 2302010112231033
0123 0123 0123 1230 | 0123 0312 2301 3012 | 2103 1320 0132 1032 | 2322101001130323
0123 0123 1023 1023 | 3012 1203 1320 3210 | 3012 0312 2130 3102 | 1000213201312323
0123 1023 1023 1023 | 0321 2130 1320 2031 | 3201 3012 1203 1203 | 0303022121303121
1023 1023 1023 1023 | 2103 3102 1032 1230 | 1023 3021 1230 0321 | 0221210123030331
"""

SHORT = """
021 10 10 | 021 10 10 | 120 012 102 | 2001201
201 10 10 | 102 21 12 | 012 201 012 | 0112002
210 10 10 | 120 21 01 | 021 210 102 | 0200211
120 10 10 | 210 01 12 | 012 201 120 | 1001022
102 10 10 10 | 102 23 20 31 | 3021 3201 1230 2031 | 300022311
012 10 10 10 | 213 31 02 10 | 1230 3012 1203 0123 | 100022133
"""

# The five cycles of the proposition on concrete cycles. In the fourth
# market woman 3 refuses everybody; her pairs are left out of the row.
CONCRETE = """
0123 0123 1302 | 1023 2103 0132 | 012 102 120 210 | 111120000222
1023 0123 0123 0123 | 3210 0132 1203 0312 | 0312 1230 2031 2103 | 2131133232000012
01324 01234 01234 01234 | 03124 31204 02134 20134 | 3210 1302 0312 3012 1320 | 11110300322032231302
012 012 021 | 021 201 012 | 102 021 120 | 212100210
012 10 10 10 | 213 31 02 10 | 1230 3012 1203 0123 | 100022133
"""


def markets(text):
    for line in text.strip().split('\n'):
        yield [part.split() for part in line.split('|')]


def priority(words, lists, order):
    """The list of pairs (man, woman)."""
    seen, out = [0]*len(words), []
    for man in map(int, order):
        rank = int(words[man][seen[man]])
        out.append((man, int(lists[man][rank])))
        seen[man] += 1
    assert seen == [len(word) for word in words]
    return out


def run(words, lists, vectors, order):
    """Pairs formed from the empty matching up to the first repetition,
    and the number of steps in one round of the cycle (0 if it settles).
    """
    pairs = priority(words, lists, order[0])
    held, seen, formed = {}, {(): 0}, []
    while True:
        for man, woman in pairs:
            rival = next((m for m, w in held.items() if w == woman), None)
            if rival == man:
                continue
            mine = lists[man].index
            if man in held and mine(str(held[man])) < mine(str(woman)):
                continue
            ranks = vectors[woman]
            if rival is not None and ranks[rival] < ranks[man]:
                continue
            break
        else:
            return formed, 0
        held.pop(rival, None)
        held[man] = woman
        formed.append((man, woman))
        state = tuple(sorted(held.items()))
        if state in seen:
            return formed, len(formed) - seen[state]
        seen[state] = len(formed)


def blocking(men, women, held):
    """The pairs that block a matching, for lists with the best first."""
    partner = {w: m for m, w in held.items()}
    return [(m, w) for m, line in enumerate(men) for w in line
            if (m not in held or line.index(w) < line.index(held[m]))
            and (w not in partner
                 or women[w].index(m) < women[w].index(partner[w]))]


def earlier_example(out):
    """Abeledo and Rothblum (1995), Example 2, numbered from 0.

    A fixed list that forms the printed pairs has each of them before
    all other pairs that block at its step. These demands go in a circle.
    """
    men = [[1, 2], [2, 3], [3, 0], [0, 1]]
    women = [[2, 3], [3, 0], [0, 1], [1, 2]]
    start = {0: 1, 1: 3, 2: 0}
    printed = [(3, 1), (1, 2), (0, 2), (2, 3), (1, 3), (3, 0), (2, 0),
               (0, 1)]
    held, before, greedy = dict(start), set(), True
    for man, woman in printed:
        pairs = blocking(men, women, held)
        greedy &= (man, woman) == next(
            (pair for pair in pairs if pair[0] == man), None)
        before |= {((man, woman), pair) for pair in pairs
                   if pair != (man, woman)}
        held = {m: w for m, w in held.items() if w != woman}
        held[man] = woman
    out.check('earlier example: two women for each man, best one taken',
              greedy and all(len(line) == 2 for line in men))
    out.check('earlier example: the printed pairs form a cycle',
              held == start)
    left = {pair for demand in before for pair in demand}
    while True:
        first = {x for x in left
                 if not any(b == x and a in left for a, b in before)}
        if not first:
            break
        left -= first
    out.check('earlier example: no fixed list forms these pairs', bool(left))


def almost_increasing(word):
    rest = [x for x in word if x]
    return rest == sorted(rest)


def condition(profile, p, q, refusals):
    """Conditions of the classification."""
    size = min(p, q)
    if size <= 2:
        return True
    if size >= 4:
        h = q if refusals else min(p - 1, q)
        return all(word[:h] == tuple(range(h)) for word in profile)
    if refusals:
        delays = [word.index(0) for word in profile]
        return (all(map(almost_increasing, profile))
                and (max(delays) <= 1 or sum(d > 0 for d in delays) == 1))
    heads = [word[:2] for word in profile]
    if (1, 2) in heads:
        heads.remove((1, 2))
        return all(head == (0, 1) for head in heads)
    return all(head in ((0, 1), (1, 0)) for head in heads)


def ordered(p, q, refusals):
    words = list(permutations(range(q)))
    return sum(condition(x, p, q, refusals) for x in product(words, repeat=p))


def unordered(p, q, refusals):
    words = list(permutations(range(q)))
    return sum(condition(x, p, q, refusals)
               for x in combinations_with_replacement(words, p))


def main():
    out = Emitter()
    cells = []
    for market in markets(THREE):
        out.check('three ' + ' '.join(market[0]), run(*market)[1] > 0)
        cells.append(' & '.join(' '.join(part) for part in market))
    words = {tuple(sorted(m[0])) for m in markets(THREE)}
    unlisted = {tuple(''.join(map(str, w)) for w in x)
                for x in combinations_with_replacement(
                    list(permutations(range(3))), 3)
                if not condition(x, 3, 3, False)}
    out.check('one market for each unlisted profile', words == unlisted)
    out.emit('certthree', len(cells), note='Markets with 3 men and 3 women')
    half = (len(cells) + 1)//2
    cells += [' & & &']*(2*half - len(cells))
    out.emit_table('three', '\n'.join(
        f'{cells[i]} & {cells[i+half]}' + r'\\' for i in range(half)))
    for key, text in (('four', FOUR), ('short', SHORT),
                      ('concrete', CONCRETE)):
        rows = []
        for number, market in enumerate(markets(text)):
            length = run(*market)[1]
            out.check(f'{key} {number}', length > 0)
            shown = [' '.join(part) for part in market]
            if key == 'concrete' and number == 3:
                shown[0], shown[1] = '0123 0123 0132', '0213 2013 0312'
            if key == 'concrete':
                shown.insert(0, '(%s)' % 'abcde'[number])
            rows.append(' & '.join(shown + [str(length)]) + r'\\')
        out.emit_table(key, '\n'.join(rows))
    # The steps from the empty matching until a matching recurs.
    steps = [len(run(*market)[0]) for text in (THREE, FOUR, SHORT)
             for market in markets(text)]
    out.check('steps counted for each row', len(steps) == 64)
    out.emit('longest', max(steps),
             note='Most steps until a matching recurs, Tables 3 and 4')
    # Exchanging the two worst women of man 0 or man 1 keeps the run.
    base = next(markets(FOUR))
    for a, b in product((0, 1), repeat=2):
        words, lists, vectors, order = base
        new = [x[:2] + x[3] + x[2] if flag and i < 2 else x
               for i, (x, flag) in enumerate(zip(lists, (a, b, 0)))]
        other = ['0132' if flag and i < 2 else x
                 for i, (x, flag) in enumerate(zip(words, (a, b, 0)))]
        out.check(f'3x4 variant {a}{b}',
                  priority(other, new, order[0])
                  == priority(words, lists, order[0])
                  and run(other, new, vectors, order)
                  == run(words, lists, vectors, order))
    rows = []
    example = list(markets(CONCRETE))[2]
    held = {}
    for step, (man, woman) in enumerate(run(*example)[0], 1):
        held = {m: w for m, w in held.items() if w != woman and m != man}
        held[man] = woman
        rows.append(f'{step} & ({man},{woman}) & '
                    + ' & '.join(str(held.get(m, '--')) for m in range(4))
                    + r'\\')
    out.emit_table('run', '\n'.join(rows))
    for p, q in ((3, 3), (3, 4), (4, 3)):
        free = 11*factorial(q-2)**3 if p == 3 else 2**p + p
        out.check(f'count {p}x{q}', ordered(p, q, False) == free)
        out.check(f'count {p}x{q} with refusals',
                  ordered(p, q, True) == 2**p + p*(q-2))
        out.check(f'classes {p}x{q} with refusals',
                  unordered(p, q, True) == p + q - 1)
    earlier_example(out)
    t = factorial(2)
    out.check('26 by formula',
              comb(2*t+2, 3) + t*comb(t+1, 2) == unordered(3, 4, False))
    out.emit('nofree', unordered(3, 4, False),
             note='Settling profiles, 3 men, 4 women, no refusals')
    out.emit('nowith', unordered(3, 4, True),
             note='Settling profiles, 3 men, 4 women, refusals')
    out.save()


if __name__ == '__main__':
    main()
