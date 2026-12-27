"""Exact comparison of powers on the two input lengths in PRIORART.md."""
from fractions import Fraction as Q


def states(i):
    area, density = Q(0), Q(1)
    loss, overhead = Q(0), Q(0)
    for _ in range(i):
        area, density = area + 3*density/2, 1 + area + density/2
        loss, overhead = loss + 3*overhead/2 + 8, loss + overhead/2 + 7
    return area, density, loss, overhead


def row(d, nu):
    # The recurrence index in the combined bound is d-2, not d-3.
    s, b, t, u = states(d-2)
    sigma = Q(77, 130)*2**d - 1 - Q(12, 65)*Q(-1, 2)**(d-1)
    assert sigma == s + Q(19, 13)*b
    parity = 1 / (s+b)
    logloss = (t + u + 1) / (s+b)
    assert parity == Q(1, 2**(d-1)-1)
    assert logloss == Q(15, 2) - Q(13, 2)*parity
    assert 1 - parity*s > 0
    ips = Q(1, nu-1)
    bare = 1 / states(d-1)[0]
    assert ips < bare < 1/sigma < parity
    if d < 5:
        bound = [None, None, Q(1), Q(2, 3), Q(4, 13)][d]
    else:
        S, B = states(d-3)[:2]
        F, C = S+B, b
        full = 1 / max(2*B, C, S+B, S+C/2)
        z = Q(-1, 2)**(d-3)
        assert full == 1 / (2**(d-2)-1 + max(Q(0), -z)/4)
        bound = 5 / (4*F + max(2*B, C))
        assert 1/bound == Q(48, 25)*2**(d-3) - Q(4, 5) + 2*z/25 - min(Q(0), z/10)
        assert parity < full < bound
    assert (parity == bound) if d == 2 else (parity < bound)
    test = Q(2, 3)**d
    assert (bound > test) == (d <= 5)
    return ips, bare, 1/sigma, parity, logloss, bound, test


print("d  IPS  standalone  ScaleShift  combined  combined-log  graph  (2/3)^d")
prev, curr = 1, 3
for d in range(2, 11):
    print(d, *row(d, curr))
    prev, curr = curr, 2*curr+prev
