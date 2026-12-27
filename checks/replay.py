"""Finite witnesses for the depth-three wire bound. No external inputs."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import sys
from time import process_time


def letter(name, *index):
    return (name, *index)


def physical_projection():
    """r=2, k=2. Keep both states, one spare column. U forward, V reversed."""
    edges = {}
    start, end = "source", "target"

    def add(a, b, key=None, sign=1):
        assert (a, b) not in edges and a != b
        edges[a, b] = key, sign

    def tree(h, side):
        def test(stage, state, kind):
            return stage * 4 + 2 * state + kind

        def row(i):
            return (h, side, "row", i)

        def col(j):
            return (h, side, "col", j)

        def link(a, b, *literal):
            if side == "V":
                a, b = b, a
            add(a, b, *literal)

        for stage, state, kind in product(range(2), repeat=3):
            i = test(stage, state, kind)
            for outcome in range(2):
                j = 2 * i + outcome
                link(row(i), col(j), letter(side, stage, kind), 2 * outcome - 1)
                if kind == 0 and outcome == 1:
                    dest = row(test(stage, state, 1))
                else:
                    s = state ^ (kind * outcome)
                    dest = (row(test(1, s, 0)) if stage == 0
                            else (h, "X", side, s))
                link(col(j), dest)
        for i, j in product(range(17), repeat=2):
            if i >= 8 or j >= 16:
                link(row(i), col(j), letter("outside", side, i, j))
        return row(0)

    for h in range(2):
        for i, j in product(range(2), repeat=2):
            add((h, "X", "U", i), (h, "X", "V", j), letter("X", i, j), 2*h-1)
            add((h, "Y", "row", i), (h, "Y", "col", j), letter("Y", i, j), 2*h-1)
        add((h, "between"), tree(h, "U"))
        add(tree(h, "V"), end)

    def guards(d):
        return [(a, b) for h in range(2) for a, b in (
            (start, (h, "Y", "row", d[0])), ((h, "Y", "col", d[1]), (h, "between")))]

    return edges, guards, start, end


def reach(adj, start, end):
    stack = [start]
    visited = {start}
    while stack:
        for b in adj.get(stack.pop(), ()):
            if b == end:
                return True
            if b not in visited:
                stack.append(b)
                visited.add(b)
    return False


def project():
    edges, guards, source, sink = physical_projection()
    vertices = {x for pair in edges for x in pair} | {source, sink}
    assert len(vertices) == 156
    groups = defaultdict(list)
    for arc, (key, sign) in edges.items():
        groups[key, sign].append(arc)
    for rev in (False, True):
        oriented = Counter()
        for (a, b), (key, sign) in edges.items():
            if rev:
                a, b = b, a
            if key is not None:
                kind = key[0]
                oriented[kind, sign] += 1
                if kind in ("U", "V"):
                    assert a[2] == ("col" if (kind == "V") != rev else "row")
                    assert b[2] != a[2]
                    assert len(groups[key, sign]) == 4
        assert oriented == {("X", -1):4, ("X", 1):4, ("Y", -1):4, ("Y", 1):4,
                            ("U", -1):16, ("U", 1):16, ("V", -1):16, ("V", 1):16,
                            ("outside", 1):644}
        assert len(groups[None, 1]) + len(guards((0, 0))) == 72
        print("transpose" if rev else "forward", "vertices", len(vertices),
              "fixed ones 72, fixed zeros", len(vertices)**2 - len(edges) - 4,
              "literal counts", sorted(oriented.items()))

    def make_adj(arcs):
        fwd, back = defaultdict(list), defaultdict(list)
        for a, b in arcs:
            fwd[a].append(b)
            back[b].append(a)
        return fwd, back

    def evaluate(arcs):
        fwd, back = make_adj(arcs)
        return reach(fwd, source, sink), reach(back, sink, source)

    def data(which, bits):
        return [arc for j, bit in enumerate(bits)
                for arc in groups[(which, j//2, j%2), 2*bit-1]]

    def route(word):
        return (word[0] & word[1]) ^ (word[2] & word[3])

    words = list(product(range(2), repeat=4))
    selectors = [data("U", u) + data("V", v) for u, v in product(words, repeat=2)]
    cells = [2*route(u) + route(v) for u, v in product(words, repeat=2)]
    assert Counter(cells) == {0:100, 1:60, 2:60, 3:36}
    all_outside = [arc for arc, (key, _) in edges.items() if key and key[0] == "outside"]
    # With the pivot fixed, even independently setting both copies of every
    # decoy arc to 0 or to 1 brackets every permissible literal assignment.
    counts = Counter()
    for d in product(range(2), repeat=2):
        assert not set(guards(d)) & set(edges)
        for extreme in range(2):
            bg = groups[None, 1] + guards(d)
            if extreme:
                bg += all_outside + [arc for arc, (key, _) in edges.items()
                                     if key and key[0] == "Y" and key[1:] != d]
            for x, y in product(words, range(2)):
                base = bg + data("X", x) + groups[("Y", *d), 2*y-1]
                # Build the decoy part once. Only the 32 enabled switch arcs vary.
                fwd, back = make_adj(base)
                for sw, cell in zip(selectors, cells):
                    for a, b in sw:
                        fwd[a].append(b)
                        back[b].append(a)
                    answer = x[cell] == y
                    assert reach(fwd, source, sink) == answer
                    assert reach(back, sink, source) == answer
                    counts[answer] += 1
                    for a, b in reversed(sw):
                        assert fwd[a].pop() == b and back[b].pop() == a
    print("per orientation, extreme decoys", sum(counts.values()), "reached", counts[True])
    assert counts == {False:32768, True:32768}

    # A legal Y assignment. Open one extra exit just on the h=1 branch.
    zero = (0, 0, 0, 0)
    base = (groups[None, 1] + guards((0, 0)) + data("X", (1, 1, 1, 1))
            + data("Y", (0, 1, 0, 0)) + data("U", zero) + data("V", zero))
    bad = ((1, "Y", "col", 1), (1, "between"))
    assert bad not in edges and bad not in base
    assert evaluate(base) == (False, False)
    assert evaluate(base + [bad]) == (True, True)
    print("negative control: second exit changes both answers from 0 to 1")


def shared(wrong_sign=False):
    # Two raw copies of one pivot, one bottom gate, two distinct recipients.
    # X[1,0] comes from a fixed address in the all-ones branch.
    u, v = (1, 1, 1, 0), (1, 1, 1, 1)
    cell = lambda a: a[0]*a[1] ^ a[2]*a[3]
    assert (cell(u), cell(v)) == (1, 0)
    for x in (0, 1):
        scores = []
        for y in (0, 1):
            g = int(y - (1-y) - 1 >= 0)
            left, right = int(x + g - 2 >= 0), int(-x - g >= 0)
            scores.append(left + right - 1)
            assert (scores[-1] >= 0) == (x == y)
        difference = scores[1] - scores[0]
        if wrong_sign:
            difference = -difference
        if (difference > 0) != bool(x):
            print("REJECT score sign", "x", x, "scores", scores, "decoded", int(difference > 0))
            raise SystemExit(1)
        assert (scores[1] - scores[0] > 0) == bool(x)
        print("cell (1,0) x", x, "scores", scores)
    # k payload gates forming a number q, one pivot reader, no direct middle wires.
    # Distinct middle thresholds all change when q=0 and the chosen pivot is read.
    for k in (2, 4, 8, 12):
        m = 1 << k
        thresholds = range(1, m)
        middle = lambda j, g, q: int(m*g + q - j >= 0)
        assert all(middle(j, 0, j-1) == 0 and middle(j, 0, j) == 1 for j in thresholds)
        touched = sum(middle(j, 0, 0) != middle(j, 1, 0) for j in thresholds)
        assert touched == m-1 and touched > 1
        assert (k+1)*touched > k+1  # distinct wire count versus distinct signals
    print("pivot gate fan-out", touched, "F", (k+1)*touched, "unique signals", k+1,
          "mean I size", F(touched, m))
    # Failure of an argument using only one query without preservation.
    changed = [int(1 + e - 2 >= 0) != int(0 + e - 2 >= 0) for e in (0, 1)]
    assert changed == [False, True]
    print("reference-only control", changed)


def exposure():
    # d uniform. S is an arbitrary sum of the m-1 decoys, conditioned upon here.
    # The switch word represents an integer in [0,m). Only its independence varies.
    for m in (4, 16, 64):
        for s in range(m):
            change = lambda z: int(s+1-z-1 >= 0) != int(s-z-1 >= 0)
            assert sum(change(z) for z in range(m)) == 1
            assert change(s)
        # One position read. The rank-one cost conditional on picking it is one.
        costs = [int(d == 0) for d in range(m)]
        assert costs[0] == 1 and F(sum(costs), m) == F(1, m)
    print("fresh reference swing", F(1, m), "versus adaptive 1, rank-one conditional 1")


def paired(coefficients, bins):
    """Two parents with one-bit inner products. Small bins force nonsingleton ties."""
    words = list(product(range(2), repeat=4))
    fair = list(product(range(2), repeat=2))
    children = {w: (w[0]*w[1], w[2]*w[3]) for w in words}
    scores = [{w: sum(a*b for a, b in zip(c, w)) for w in words} for c in coefficients]
    orders = [sorted(words, key=lambda w: (s[w], w)) for s in scores]
    records = {w: tuple(bins*order.index(w)//16 for order in orders) for w in words}
    joint = Counter()
    eta = F()
    for rec in set(records.values()):
        group = [w for w in words if records[w] == rec]
        counts = Counter(children[w] for w in group)
        p = {}
        for i in range(2):
            for prefix in {children[w][:i] for w in group}:
                block = [children[w][i] for w in group if children[w][:i] == prefix]
                p[prefix] = F(sum(block), len(block))
                eta += F(len(block), 16) * abs(p[prefix] - F(1, 2))

        def interval(bit, prob):
            return (0, prob) if bit else (prob, 1)

        # Joint probability of a specific word and a fair vector within the class.
        kernel = {}
        for w, q in product(group, fair):
            z = children[w]
            mass = F(1, counts[z])
            for i in range(2):
                lo, hi = interval(z[i], p[z[:i]])
                a, b = interval(q[i], F(1, 2))
                mass *= max(0, min(hi, b) - max(lo, a))
            kernel[w, q] = mass
        for w in group:
            assert sum(kernel[w, q] for q in fair) == F(1, len(group))
        for q in fair:
            assert sum(kernel[w, q] for w in group) == F(1, 4)
        for w, v in product(group, repeat=2):
            joint[w, v] = F(len(group), 16) * sum(
                4*kernel[w, q]*kernel[v, (1-q[0], 1-q[1])] for q in fair)
    assert all(records[w] == records[v] for w, v in joint)
    for w in words:
        assert sum(joint[w, v] for v in words) == F(1, 16)
        assert sum(joint[v, w] for v in words) == F(1, 16)
    equal = sum(mass * sum(i == j for i, j in zip(children[w], children[v]))
                for (w, v), mass in joint.items())
    assert equal <= 2*eta
    # Check every possible tied cutoff, with the reference mixed over classes.
    for s in scores:
        for t in set(s.values()):
            split = {records[w] for w in words if s[w] < t}
            split &= {records[w] for w in words if s[w] >= t}
            flip = sum(mass for (w, v), mass in joint.items() if (s[w] >= t) != (s[v] >= t))
            assert flip <= F(sum(records[w] in split for w in words), 16) <= F(1, bins)
    print("marked gates", len(scores), "E agreements", equal, "2 sum eta", 2*eta)
    return joint


def couplings():
    # X can affect the mark set. Both kernels leave either word uniform.
    laws = [paired([], 2), paired([(2, -1, 2, 0), (0, 1, 1, -1)], 2)]
    assert laws[0] != laws[1]
    for pair_law in laws:
        for e in product(range(2), repeat=2):
            grid = Counter()
            for pair, a in pair_law.items():
                for other, b in pair_law.items():
                    grid[pair[e[0]], other[e[1]]] += a*b
            assert len(grid) == 256 and set(grid.values()) == {F(1, 256)}
    # Corrupt group independence while keeping both pairs' individual laws.
    reused = Counter()
    for pair, mass in laws[0].items():
        reused[pair[0], pair[0]] += mass
    assert len(reused) == 16 and set(reused.values()) == {F(1, 16)}
    print("256 word combinations at each fixed grid point, only", len(reused),
          "when one reference is reused across groups")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if sys.argv[1:] == ["--wrong-sign"]:
        shared(wrong_sign=True)
        raise SystemExit("Reversed sign unexpectedly passed")
    if sys.argv[1:]:
        raise SystemExit("usage: replay.py [--wrong-sign]")
    project()
    shared()
    exposure()
    couplings()
    assert process_time() < 600
    if sys.platform in ("darwin", "linux"):
        from resource import RUSAGE_SELF, getrusage
        usage = getrusage(RUSAGE_SELF)
        assert usage.ru_utime + usage.ru_stime < 600
        unit = 1 if sys.platform == "darwin" else 1024
        assert usage.ru_maxrss * unit < 256*1024*1024
