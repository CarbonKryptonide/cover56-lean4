"""Replay the finite checks in the covering-number proof using exact arithmetic."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def check(condition, context):
    if not condition:
        raise ValueError(context)


def verify_cover(blocks, v, k, strength):
    check(len(set(blocks)) == len(blocks), "repeated witness block")
    ground = frozenset(range(v))
    check(all(len(block) == k and block <= ground for block in blocks), "block size")
    count = 0
    for subset in combinations(range(v), strength):
        check(any(all(x in b for x in subset) for b in blocks), ("uncovered", subset))
        count += 1
    return count


def check_baseline():
    blocks = []
    for normal, side in product(range(1, 8), range(2)):
        block = {x for x in range(56) if ((x // 7 & normal).bit_count() % 2) == side}
        check(len(block) == 28, (normal, side))
        block.add(min(set(range(56)) - block))
        blocks.append(frozenset(block))
    check(len(blocks) == 14, "number of affine blocks")
    triples = verify_cover(blocks, 56, 29, 3)

    parts = [frozenset(range(i, min(i + 14, 55))) for i in range(0, 55, 14)]
    link = []
    for a, b in combinations(parts, 2):
        union = a | b
        if len(union) == 27:
            union |= frozenset([min(set(range(55)) - union)])
        link.append(union)
    pairs = verify_cover(link, 55, 28, 2)
    check(len(link) == 6 and triples == 27720 and pairs == 1485, "witness totals")
    check(28 < 55 and 5 * 28 < 3 * 55 and 3 * (28**2 // 4) < 27**2,
          "five-block link exclusion")
    check(7 * 56 - 13 * 29 == 15 and 7 * 56 - 12 * 29 == 44 and 44 > 2 * 12,
          "degree floor and nonsaturated small family")
    print(f"Upper bound: {triples} triples. Link: {pairs} pairs. Small families excluded.")


def check_saturation():
    need = 3 * 27**2
    pre = {}
    refined = {}
    small = []
    for b in range(14):
        for u in range(4, b - 1):
            for w in range(u, b - 1 - u):
                cap = 196 * (u + w) + 210 * (b - 2 - u - w)
                if b < 13:
                    small.append(cap + u * w)
                    continue
                pre[u, w] = cap + u * w
                if cap + u * w < need:
                    continue
                # A second partner of either endpoint loses 196−27 cross-pairs.
                check(cap + u * w - (196 - 27) < need, ("second partner", u, w))
                assigned = min(w * (28 * (u - 2) // 26), u * (28 * (w - 2) // 26))
                if cap + assigned >= need:
                    refined[u, w] = cap + assigned - need
    check(max(small) == 2004 < need, "saturated small family")
    check(pre == {(4, 4): 2214, (4, 5): 2204, (4, 6): 2194, (4, 7): 2184,
                  (5, 5): 2195, (5, 6): 2186}, pre)
    check(refined == {(4, 4): 19, (4, 5): 7}, refined)
    for (u, w), loss in refined.items():
        check(210 - 2 * 27 > loss, ("same-side saturated pair", u, w))
        cap = 196 * (u + w) + 210 * (11 - u - w)
        cross_pairs = min(u, w)
        check(15 > 2 * (1 + cross_pairs), ("available low point", u, w))
        check(cap + cross_pairs - need == {(4, 4): 15, (4, 5): 1}[u, w], (u, w))
        for a in range(28):
            check(196 - a * (28 - a) >= 4 * (a - 16) + 4, ("endpoint loss", a))
            check(210 - a * (29 - a) >= 4 * (a - 16) + 2, ("neither loss", a))
        for n in range(11 - u - w + 1):
            required_loss = 4 * (81 - 5 * 16) + 4 * (5 - n) + 2 * n
            check(required_loss >= 18 > cap + cross_pairs - need, (u, w, n))
    print(f"Saturation: all six unordered budgets {pre}; refined losses {refined}; closed.")


def rank_tuples():
    survivors = {}
    for u, eta, p in product(range(1, 14), range(42), range(57)):
        if p + 2 * u + eta > 11 or p > 15 + eta:
            continue
        cap = min(41 - eta, 8 * (2 ** (u - 1)))
        if u <= 3:
            cap = min(cap, 29)
        if u == 4:
            cap = min(cap, 32)
        lower = max(0, 41 - 2 * eta - 3 * p)
        for f in range(lower, cap + 1):
            if p > 0 and eta == 0 and f == 41:
                continue
            if eta > 0 and f == 41 - eta:
                continue
            survivors.setdefault((u, eta, p), []).append(f)
    expected = {(3, 0, 4): [29], (3, 0, 5): [26, 27, 28, 29],
                (3, 1, 4): [27, 28, 29], (3, 2, 3): [28, 29], (3, 3, 2): [29],
                (4, 0, 3): [32], (5, 0, 0): [41], (5, 0, 1): [38, 39, 40],
                (5, 1, 0): [39]}
    check(survivors == expected, survivors)
    return survivors


def check_small_coranks(survivors):
    for (u, eta, p), sizes in survivors.items():
        if u == 3:
            for f, c in product(sizes, range(3, 8)):
                e = 41 - eta - f
                check(f > 3 * 8 and (c - 1) * (29 - e) > c * (29 - f), (eta, p, f, c))
    check(7 * (29 - 8) - 3 * (56 - 8) == 3 < 8, "corank four fibres")
    d = [6] * 9 + [7] * 4
    solution = [Q(1, 13)] * 9 + [Q(4, 13)] * 4
    gram = [[3 + (x - 3 if i == j else 0) for j in range(13)] for i, x in enumerate(d)]
    check(all(sum(a * b for a, b in zip(row, solution)) == x
              for row, x in zip(gram, d)), "Gram solve")
    check(sum(x * y for x, y in zip(d, solution)) == Q(166, 13) != 13, "Gram norm")
    check((15 * 3) % 2 == 1, "odd total low excess")
    # Alternatively, the 7 kernel components all have even order >= 2.
    even = tuple(range(2, 16, 2))
    possible = [parts for parts in combinations_with_replacement(even, 7) if sum(parts) <= 15]
    check(possible == [(2,) * 7] and 15 - sum(possible[0]) == 1, "zero-deficit parity")
    print(f"Rank tuples: {survivors}. Corank three, four and zero-deficit parity closed.")


def moment_vectors(values):
    # Nine possible column counts, with 13 columns and fixed first two moments.
    return set(items for items in combinations_with_replacement(values, 13)
               if sum(items) == 48 and sum(t*t for t in items) == 216)


def check_projection_constants():
    # The low Gram matrix is 3(I+J). The all-ones residual has norm 7/3.
    gram = [[3 + 3*(i == j) for j in range(8)] for i in range(8)]
    inverse = [[Q(i == j, 3) - Q(1, 27) for j in range(8)] for i in range(8)]
    check(all(sum(gram[i][k] * inverse[k][j] for k in range(8)) == (i == j)
              for i, j in product(range(8), repeat=2)), "low Gram inverse")
    check(13 - sum(6 * inverse[i][j] * 6 for i, j in product(range(8), repeat=2))
          == Q(7, 3), "all-ones perpendicular norm")
    check(Q(13 * 15**2 - 30 * 48 + 216, 21**2) == Q(27, 7), "fixed center norm")
    check(Q(216 - 9 * 48 + 36 * 13, 63) == 4, "projector trace")
    check(7 * 29 - 3 * 56 == 35, "normal excess row sum")


def check_covariance():
    check_projection_constants()
    first = (1,) + (3,) * 9 + (6, 7, 7)
    second = (2, 2) + (3,) * 8 + (6, 6, 8)
    third = (0,) + (3,) * 8 + (6,) * 4
    allowed = {
        (1, 0, 1): {1, 2, 3, 6, 7, 8},
        (0, 1, 1): {2, 3, 6, 7},
        (0, 1, 2): {1, 2, 3, 6, 7, 8},
        (0, 1, 3): {0, 1, 2, 3, 6, 7, 8},
    }
    expected = {(1, 0, 1): {first, second}, (0, 1, 1): set(),
                (0, 1, 2): {first, second}, (0, 1, 3): {first, second, third}}
    for (eta, p, r), values in allowed.items():
        n = 41 - eta - r
        if eta:
            # One degree-eight row, with t dot w = 24.
            squared_counts = [13*29**2 + 4*216 + 8 - 4*29*48 - 2*29*8 + 4*24]
            check(squared_counts == [5869] and 7*n-Q(5869, n) == Q(4778, 39),
                  "degree-eight exception trace")
        else:
            deficits = [xs for xs in combinations_with_replacement(range(1, 4), r)
                        if sum(xs) == 3]
            check(deficits == {1: [(3,)], 2: [(1, 2)], 3: [(1, 1, 1)]}[r], (r, deficits))
            # Squared norm of all-high column totals, then subtract exceptional rows.
            base = 13*29**2 + 4*216 + 6 - 4*29*48 + 2*29*6 - 4*27
            check(base == 6475, base)
            squared_counts = []
            for mu in combinations_with_replacement(range(3, 8), r*(r-1)//2):
                squared_counts.append(base - 2*(158*r - 3) + 7*r + 2*sum(mu))
        fixed_trace = Q(22*n, 7)
        check(fixed_trace > 105 and all(7*n - Q(d, n) > 105 for d in squared_counts),
              ("four-dimensional covariance", eta, p, r))
        fixed_allowed = set()
        centered_allowed = {d: set() for d in squared_counts}
        for t, s, d in product(range(9), range(p + 1), range(r + 1)):
            a = 29 - 2*t + s - d
            check(0 <= a <= n, (eta, p, r, t, s, d))
            q = 1 - Q(t*(9-t), 27) - Q(3, 7)*(1-Q(2*t, 9))**2
            center = Q(15-t, 21)
            check(q == Q(t*t-9*t+36, 63) > 0, t)
            energy = (1-2*center)*a + n*center**2
            if (fixed_trace-105)*q <= energy <= 35*q:
                fixed_allowed.add(t)
            var = Q(a*(n-a), n)
            for total in centered_allowed:
                if (7*n-Q(total, n)-105)*q <= var <= 35*q:
                    centered_allowed[total].add(t)
        check(fixed_allowed == values and all(v == values for v in centered_allowed.values()),
              (eta, p, r, fixed_allowed, centered_allowed))
        check(moment_vectors(values) == expected[eta, p, r], (eta, p, r, values))
        print(f"Covariance (eta,p,exceptions)={(eta,p,r)}: {sorted(values)},"
              f" moments {sorted(expected[eta,p,r])}.")
    check(all(bits[0] == 0 for bits in product(range(2), repeat=4)
              if sum(a*b for a, b in zip((-2, 3, 4, 4), bits)) == 3), "t=1 row")
    check(all(bits[0] == bits[1] == bits[-1] for bits in product(range(2), repeat=5)
              if sum(a*b for a, b in zip((-1, -1, 3, 3, 5), bits)) == 3), "t=2/8 row")
    check(29-2-3 > 0 and 29-4-3 > 29-16+1 and 25 % 3 != 0,
          "column totals and exceptional mod three")


def main():
    check_baseline()
    check_saturation()
    check_small_coranks(rank_tuples())
    check_covariance()
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
