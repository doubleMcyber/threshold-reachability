"""Exact per-piece multipliers of D7 and the half-open derivative inequality."""
from fractions import Fraction as F
from itertools import product
from sys import argv


def multipliers(nq, nz, q, qp, dependent):
    # Each Q coordinate has marginal qp and all of them move together.
    # The corruption uses the first Z mark for Q as well when q=qp.
    s = nq+nz
    costs = [F(0) for _ in range(s)]
    total = F(0)
    for zs in product((0, 1), repeat=nz):
        l = sum(zs)
        for use_q in (False, True):
            if dependent and q == qp:
                p = F(zs[0] == use_q)
            else:
                p = qp if use_q else 1-qp
            p *= q**l * (1-q)**(nz-l)
            total += p
            if not use_q or not l:
                continue
            for i, hit in enumerate((use_q,)*nq+zs):
                costs[i] += (1+l)*p*hit
    assert total == 1
    for i, cost in enumerate(costs):
        assert cost <= 3*s*q*qp, (nq,nz,q,qp,i,cost,3*s*q*qp)
        if i < nq:
            assert cost <= 2*nz*q*qp
        else:
            assert cost == qp*q*(2+(nz-1)*q)
    return max(costs)/(s*q*qp)


def check(flag):
    tested, best = 0, F(0)
    for r in (16, 8, 4, 2, 1):
        for a in (1, 2, 4, 8, 16):
            if a > r:
                continue
            for m,n in product(range(1, 6), repeat=2):
                ratio = multipliers(m,n,F(1,r),F(1,a),flag == "--mark-adaptive")
                best = max(best, ratio)
                tested += 1
    print(tested, "mark laws, max cost ratio", best)
    total = 0
    for lo, distance, weight in product(range(-5, 6), range(1, 6), range(1, 10)):
        if weight < distance:
            continue
        hi = lo+weight
        # Translate interval to [0,distance). Both cutoffs include equality.
        increase = sum((hi >= cut)-(lo >= cut) for cut in (0,distance))
        for p in (F(1, 4),F(1, 2),F(3, 4)):
            def inside(x):
                if flag == "--closed-derivative":
                    return 0 <= x <= distance
                return 0 <= x < distance
            actual = (1-p)*inside(lo)+p*inside(hi)
            assert increase >= actual, (lo,hi,distance,p,actual,increase)
            total += 1
    print(total, "interval slope cases")


if __name__ == "__main__":
    assert argv[1:] in ([], ["--mark-adaptive"], ["--closed-derivative"])
    check(argv[-1])
