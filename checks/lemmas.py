"""Small exact instances of the interval, ordered-tag and counting arguments."""
from fractions import Fraction as Q
from itertools import product


def interval_jumps():
    # With all other bits fixed, a bit of weight w >= v has two possible sums.
    checks = 0
    for w in range(1, 6):
        for v in range(1, w + 1):
            for s in range(-6, 7):
                for p in (Q(1, 4), Q(1, 2), Q(3, 4)):
                    mass = (1 - p) * (0 <= s < v) + p * (0 <= s + w < v)
                    jumps = int(s < 0 <= s + w) + int(s < v <= s + w)
                    assert jumps >= mass
                    checks += 1
    # Removing the lower threshold loses an interval reached by a one.
    s, w, v = -1, 1, 1
    assert s + w == 0 and int(s < v <= s + w) < Q(1, 2)
    print("two-tail jumps", checks, "one-tail failure at sums", (s, s + w))


def ranks():
    # Two three-bit halves interleaved, with equal signed contributions.
    half = list(product((0, 1), repeat=3))
    whole = list(product((0, 1), repeat=6))
    pairs = [(2, 4), (3, 5), (4, 8), (4, 16)]
    checked = ambiguous = wrong = 0
    bad_tie = None
    for a in ((0,)*6, (1, 0, -1, 1, 1, -1), (-1, 2, 1, 0, 1, -2)):
        def score(z):
            return sum(x*y for x, y in zip(a, z))

        def combine(u, v):
            return tuple(x for pair in zip(u, v) for x in pair)

        ordered = sorted(whole, key=lambda z: (score(z), z))
        rank = {z: i for i, z in enumerate(ordered)}
        def part(v):
            return score(combine((0, 0, 0), v))

        vs = sorted(half, key=lambda v: (part(v), v))
        reverse_ties = sorted(half, key=lambda v: (part(v), tuple(-x for x in v)))
        for k, j in pairs:
            for u in half:
                def label(v):
                    return k * rank[combine(u, v)] // len(whole)

                labels = list(map(label, vs))
                assert labels == sorted(labels)
                bad = list(map(label, reverse_ties))
                if bad_tie is None and bad != sorted(bad):
                    bad_tie = (u, k, bad)
                tags = {}
                for i, v in enumerate(vs):
                    tags.setdefault(j * i // len(vs), []).append(label(v))
                blocks = [t for t in tags.values() if len(set(t)) > 1]
                assert len(blocks) <= k - 1
                errors = sum(x != t[0] for t in tags.values() for x in t)
                assert Q(errors, len(vs)) <= Q(2*(k-1), j)
                if j >= len(vs):
                    assert errors == 0
                checked += 1
                ambiguous += len(blocks)
                wrong += errors
    assert bad_tie is not None and wrong > 0
    print("fixed-half orders", checked, "split tags", ambiguous, "representative errors", wrong)
    print("REJECT inconsistent tie order at (half, bins, labels)", bad_tie)


def counts():
    # Verify the nonlinear relaxation without square roots. W includes residual
    # wires not in the three charged classes. Enumerate zero costs too.
    checked = 0
    for w in range(25):
        for b in range(w + 1):
            for f in range(w - b + 1):
                for m in range(w - b - f + 1):
                    assert 27*b*f*f <= 4*w**3
                    assert m + f <= w - b
                    if w and 27*b*f*f == 4*w**3:
                        assert 3*b == w and 3*f == 2*w and m == 0
                    checked += 1
    target = (Q(10, 3), -Q(4, 3))  # exponents of n and log n
    assert (Q(3, 2)*target[0] - 1, Q(3, 2)*target[1]) == (4, -2)
    assert target[0]/2 == Q(5, 3)
    for m in range(4, 129):
        available = sum(2**i for i in range(m//2 + 1))
        assert available == (1 << (m//2 + 1)) - 1 < (1 << (m - 1))
    print("scalar budgets", checked, "short-message counts for m from 4 through 128")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    interval_jumps()
    ranks()
    counts()
