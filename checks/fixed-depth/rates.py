"""Exact exponents only. Compare simultaneous update, diagonalization and budgets."""

from fractions import Fraction as F


def power(d=0, l=0):
    # D^d L^l. Lexicographic order is asymptotic for each fixed depth.
    return (F(d), F(l))


def mul(*terms):
    return tuple(map(sum, zip(*terms)))


def exp(term, a):
    return tuple(v * a for v in term)


def div(x, y):
    return mul(x, exp(y, -1))


one, D, L = power(), power(1), power(0, 1)
sqrt = F(1, 2)


def iterate(k):
    s, b = F(0), F(1)
    for _ in range(k):
        s, b = s + 3 * b / 2, 1 + s + b / 2
    return s, b


def spectral(i):
    # independently track the two eigen-coordinates 1+s+b and 3b-2(1+s)
    total, small = F(2) ** (i + 1), F(-1, 2) ** i
    b = (2 * total + small) / 5
    return total - 1 - b, b


def earlier(N, rounds):
    n = exp(N, sqrt)
    w = mul(N, D)  # factor rho left out
    P, H = one, D
    for i in range(rounds):
        s, b = iterate(i)
        assert (s, b) == spectral(i)
        assert P == power(-s) and H == power(b)
        assert mul(n, P)[0] > 0 and H[0] > 0
        q = exp(H, -3 * sqrt)
        Pnext = mul(P, q)
        Hnext = div(mul(D, exp(H, sqrt)), P)
        U = mul(N, P, H)  # omit sqrt(rho)
        assert div(mul(U, q), H) == mul(N, Pnext)
        assert mul(U, q, q, exp(H, sqrt)) == mul(N, Pnext)
        assert mul(w, q, exp(H, sqrt)) == mul(N, Pnext, Hnext)
        assert Hnext[0] > H[0]
        P, H = Pnext, Hnext
    return P, H


def ordinary(d):
    h = d - 3
    S, B = iterate(h)
    C = iterate(h + 1)[1]
    tau = max(B, C / 2)
    z = max(2 * tau, S + tau)
    N = power(z, 1 if h == 1 else 4)
    n = exp(N, sqrt)
    P, H = earlier(N, h)
    M = mul(N, P)
    if h == 1:
        assert z == F(13, 4) and S == B == F(3, 2)
        T = r = n
    else:
        assert S > tau
        T = div(M, L)
        assert T == power(tau, 3) and T[0] < n[0]
        r = div(T, L)  # omit a growing log L factor
    g = div(n, T)
    Delta = div(M, T)
    q = power(-3 * iterate(h - 1)[1] / 2)
    assert T[0] > 0 and Delta >= L and Delta[0] < T[0]
    assert mul(g, q)[0] < 0
    assert mul(H, L, L) < r if h == 1 else mul(H, L, L) <= r
    assert div(mul(N, D, exp(H, sqrt)), M) == power(C)
    assert power(C) <= div(mul(r, r), L)  # rho supplies strict o
    return 1 / z


def margins(S, B, C, lam):
    return ((S - B - 5 * lam) / 2, S + B - C - 5 * lam)


def split(d):
    h = d - 3
    S, B = iterate(h)
    C = iterate(h + 1)[1]
    total = S + B
    assert total == 2 ** (d - 2) - 1
    assert 2 * B - C == F(-1, 2) ** h / 2
    # Derive the optimum from the two nonnegative margins in (D5).
    lam = min(S - B, total - C) / 5
    assert 0 < 2 * lam < B and S < 2 * B
    assert min(margins(S, B, C, lam)) == 0
    z = total - lam
    N = power(z, 5)
    n = exp(N, sqrt)
    Pj, H0 = earlier(N, h - 1)
    A = mul(N, Pj)
    assert A[0] > n[0]
    q = mul(exp(H0, -3 * sqrt), exp(L, -2))
    qp = div(n, A)  # gamma suppressed
    Ph = mul(Pj, q)
    M = mul(N, Ph)
    H = div(mul(N, D, exp(H0, sqrt)), A)
    assert H == power(B) and H0[0] < H[0]
    assert M == power(B - lam, 3)
    assert div(n, H) == power((S - B - lam) / 2, F(5, 2))
    assert M[0] < n[0] and qp[0] > q[0]
    ref = div(mul(N, D, exp(H, sqrt)), M)
    assert ref == power(C, 2)
    K, c, T = div(M, mul(L, L)), power(lam), div(M, L)
    R, P, g = div(K, c), mul(K, c), div(n, T)
    t = div(n, mul(L, P))
    m = exp(mul(K, t), 2)
    assert P == mul(H, L)
    assert all(x[0] > 0 for x in [K, c, T, R, P, g, t])
    assert mul(g, g, T, Ph) == L and mul(g, q)[0] < 0
    assert m == div(N, mul(c, c, L, L))
    assert mul(n, H) <= div(m, exp(L, sqrt))
    assert mul(c, c, ref, L) <= m
    assert mul(n, H0, L) < m and mul(n, L) < m
    U = mul(A, H0)
    assert mul(U, q, qp, exp(H0, sqrt)) == div(n, mul(L, L))
    assert mul(N, D, qp, exp(H0, sqrt)) == mul(n, H)
    assert mul(U, q, q, exp(H0, sqrt)) == div(M, mul(L, L))
    assert mul(N, D, q, exp(H0, sqrt)) == mul(M, H)
    e = 1 / z
    assert e == 5 / (4 * total + max(2 * B, C))
    # An independent integer denominator after clearing the smaller eigenmode.
    x = 2 ** h
    offset = 4 if h % 2 == 0 else 1
    assert e == F(50 * x, 96 * x * x - 40 * x + offset)
    assert e > ordinary(d)
    return S, B, C, lam, e, 5 * e


def bad_branch(d, take_first):
    S, B = iterate(d - 3)
    C = iterate(d - 2)[1]
    lam = (S - B if take_first else S + B - C) / 5
    loss = margins(S, B, C, lam)
    if min(loss) < 0:
        return f"reject d={d}, lambda={lam}, margins=({loss[0]}, {loss[1]})"
    raise AssertionError("incorrect branch passed")


if __name__ == "__main__":
    assert ordinary(4) == F(4, 13)
    print("d  S  B  C  lambda  delta  log-power  ordinary-delta")
    for depth in range(5, 11):
        row = split(depth)
        print(depth, *row, ordinary(depth))
    print(bad_branch(5, False))
    print(bad_branch(6, True))
