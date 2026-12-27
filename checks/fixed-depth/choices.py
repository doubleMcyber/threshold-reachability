"""Exact checks of whole-side bins, orientation coupling and shared randomness."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv


words = tuple(product(range(2), repeat=4))
targets = tuple(product(range(2), repeat=2))


def bins(weights, k):
    def score(z):
        return sum(a*b for a, b in zip(weights, z))
    order = sorted(words, key=lambda z: (score(z), z))
    rank = {z: i*k//len(order) for i, z in enumerate(order)}
    count = 0
    for threshold in range(-14, 15):
        split = {rank[a] for a, b in product(words, repeat=2)
                 if rank[a] == rank[b] and score(b) < threshold <= score(a)}
        assert len(split) <= 1
        assert F(sum(rank[z] in split for z in words), len(words)) <= F(2, k)
        count += 1
    return rank, count


def maximum_coupling(class_, indices):
    counts = Counter(tuple(w[i] for i in indices) for w in class_)
    m = len(class_)
    p = {t: F(counts[t], m) for t in targets}
    u = F(1, 4)
    diag = {t: min(u, p[t]) for t in targets}
    tv = 1-sum(diag.values())
    law = {}
    for a, b in product(targets, repeat=2):
        transfer = (u-diag[a])*(p[b]-diag[b])/tv if tv else 0
        law[a, b] = (diag[a] if a == b else 0)+transfer
    for a in targets:
        assert sum(law[a, b] for b in targets) == u
        assert sum(law[b, a] for b in targets) == p[a]
    assert sum(law[a, b] for a, b in law if a != b) == tv
    # Exponentiate (Q4) to check without floating point logarithms.
    rhs = F(4**m * prod(c**c for c in counts.values()), m**m)
    lhs = 2*tv**2*m
    assert rhs**lhs.denominator >= 2**lhs.numerator
    return p, tv, law


def complete(class_, indices, actual):
    # Rectangles for the common four uniforms are represented by interval lengths.
    options = [z for z in class_ if tuple(z[i] for i in indices) == actual]
    expected = F(1, len(options))
    for w in options:
        choices = options
        mass = F(1)
        mismatch = F(0)
        for i in range(4):
            if i in indices:
                continue
            one = F(sum(z[i] for z in choices), len(choices))
            lo, hi = (F(0), one) if w[i] else (one, F(1))
            mismatch += (max(0, hi-F(1, 2)) if w[i] else max(0, F(1, 2)-lo))/(hi-lo)
            mass *= hi-lo
            choices = [z for z in choices if z[i] == w[i]]
        assert mass == expected
        yield w, mass, mismatch


def run(broken):
    total, cutoffs = 0, 0
    tv_sum, mismatch_sum = F(0), F(0)
    for k in (1, 2, 3, 5, 19):
        records = []
        for coeff in ((4, 0, -1, 2), (3, 3, -1, -1)):
            rank, n = bins(coeff, k)
            records.append(rank)
            cutoffs += n
        fibers = defaultdict(list)
        for z in words:
            fibers[tuple(r[z] for r in records)].append(z)
        for fiber in fibers.values():
            for leaf, idx in product(targets, (0, 1)):
                indices = (idx, 2+leaf[0])
                p, tv, law = maximum_coupling(fiber, indices)
                actual_mass = Counter()
                missed = F(0)
                for flips in product(range(2), repeat=3):
                    use = (0, 0, 0) if broken else flips
                    want = (leaf[0] ^ use[0], leaf[1] ^ use[1+leaf[0]])
                    for actual in targets:
                        cond = 4*F(law[want, actual])
                        actual_mass[actual] += cond/8
                        missed += cond/8 * (actual != want)
                assert missed == tv, (k, leaf, idx, missed, tv)
                assert actual_mass == p, (k, leaf, idx, actual_mass, p)
                recovered = Counter()
                mismatch = F(0)
                for actual in targets:
                    if not p[actual]:
                        continue
                    for z, mass, errors in complete(fiber, indices, actual):
                        recovered[z] += p[actual]*mass
                        mismatch += p[actual]*mass*errors
                assert all(recovered[z] == F(1, len(fiber)) for z in fiber)
                total += len(fiber)
                tv_sum += tv*len(fiber)
                mismatch_sum += mismatch*len(fiber)
    print("class-weighted path tests", total, "cutoffs", cutoffs,
          "mean mismatch", tv_sum/total, "mean nonpath distance", mismatch_sum/total)


if __name__ == "__main__":
    assert argv[1:] in ([], ["--no-flips"])
    run(len(argv) > 1)
