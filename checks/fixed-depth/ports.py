"""Finite checks of crossing relations and of a fully wired two-mode selector."""
from collections import defaultdict, deque
from itertools import product


def lift(mat):
    # Add one unused port at each end. Shift by one on the row side and
    # reverse on the column side. Saturate all off-product decoys.
    n = len(mat)
    ix = range(n + 1)
    left = [[i < n and j == i+1 for j in ix] for i in ix]
    right = [[i > 0 and j == n-i for j in ix] for i in ix]
    mid = [[i == 0 or j == 0 or mat[i-1][n-j] for j in ix] for i in ix]
    return left, mid, right


def multiply(a, b):
    return [[any(x and y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def check_lifts():
    for bits in product((0, 1), repeat=4):
        mat = [bits[:2], bits[2:]]
        chain = [z for x in lift(mat) for z in lift(x)]
        cur = chain[0]
        for m in chain[1:]:
            cur = multiply(cur, m)
        for i, j in product(range(4), repeat=2):
            assert cur[i][j] == (i < 2 and j < 2 and mat[i][j])
    print("9 matrices, two contractions, all 16 relations preserved with decoys on")


# Each bit of an integer denotes one query (p,a,i,q,b,j,y).
tests = list(product((0, 1), repeat=7))
all_on = (1 << len(tests)) - 1
zero_one = (0, 1)


def where(fn):
    return sum(1 << k for k, x in enumerate(tests) if fn(*x))


def cell(p, a, i, q, b, j):
    return 32*p + 16*a + 8*i + 4*q + 2*b + j


class Graph:
    def __init__(self):
        self.n = 0
        self.edges = defaultdict(list)
        self.data, self.badcolor = [], []
        self.start, self.end = self.vertex(), self.vertex()
        self.qrow, self.qcol = self.vertex(), self.vertex()
        self.deadrow, self.deadcol = self.term(), self.term()
        self.edge(self.deadrow[1], self.qrow)
        self.edge(self.qcol, self.deadcol[0])
        self.edge(self.qrow, self.qcol)

    def vertex(self):
        self.n += 1
        return self.n

    def edge(self, s, t, mask=all_on):
        self.edges[s].append((t, mask))

    def term(self):
        first, last = self.vertex(), self.vertex()
        self.edge(last, first)
        return first, last

    def link(self, s, t):
        middle = self.term()
        self.edge(s[0], middle[1])
        self.edge(middle[0], t[1])

    def word(self, s, t, mask):
        row, col = self.vertex(), self.vertex()
        tr, tc = self.term(), self.term()
        self.link(s, tr)
        self.edge(tr[1], row)
        self.edge(row, col, mask)
        self.edge(col, tc[0])
        self.link(tc, t)
        self.edge(self.qrow, col)
        self.edge(row, self.qcol)

    def label(self):
        r, c = [self.vertex() for _ in zero_one], [self.vertex() for _ in zero_one]
        # Each Z label has two fixed connector accesses in either direction,
        # including every path interior. Only one access per direction can be used.
        for _ in zero_one:
            tin, tout = self.term(), self.term()
            for i in zero_one:
                self.edge(tin[1], r[i])
                self.edge(c[i], tout[0])
        for u, v in product(c, r):
            self.edge(u, v)
        return r, c, tin, tout

    def zpath(self, s, t, mask=all_on):
        mid = self.label()
        self.edge(s[0][0], mid[1][1], mask)
        self.edge(mid[0][0], t[1][1])

    def switch(self, s, t, mask):
        left, right = self.label(), self.label()
        self.link(s, left[2])
        self.link(right[3], t)
        # Extra bundle members, with no Z demand through them.
        self.link(s, self.label()[2])
        self.link(self.label()[3], t)
        self.zpath(left, right, mask)

    def branch(self, e):
        src, sink, left, right = [self.term() for _ in range(4)]
        self.edge(self.start, src[0])
        self.edge(sink[1], self.end)
        self.link(right, sink)
        entry, exit_ = self.label(), self.label()
        self.link(src, entry[2])
        self.link(exit_[3], left)
        tails, heads = [self.label(), self.label()], [self.label(), self.label()]
        self.zpath(entry, tails[0])
        self.zpath(heads[0], exit_)
        for x, y in product(zero_one, repeat=2):
            mask = all_on if x or y else where(lambda *v: v[-1] == e)
            self.edge(tails[x][0][0], heads[y][1][1], mask)
        self.parallel = tails[0][0][1], heads[0][1][0]
        ls = self.side(left, False)
        rs = self.side(right, True)
        for p, a, i, q, b, j in product(zero_one, repeat=6):
            k = cell(p, a, i, q, b, j)
            for l, r in product(ls[p, a, b, i], rs[q, b, a, j]):
                self.data.append((l[1], r[0], k, e))
            # Incorrect replication over the other left color.
            self.badcolor.append((ls[p, a, 1-b, i][0][1], rs[q, b, a, j][0][0], k, e))

    def side(self, root, reverse):
        def add(fn, s, t, *args):
            fn(t, s, *args) if reverse else fn(s, t, *args)

        pos = 3 if reverse else 0
        sel = (0, 1) if reverse else (1, 0)
        flip = int(reverse)
        rows, parents = [self.term(), self.term()], [self.term(), self.term()]
        out = [self.term(), self.term()]
        col = {(j, z): self.term() for j, z in product(zero_one, repeat=2)}
        for i in zero_one:
            add(self.switch, root, rows[i], all_on if i == sel[0] else 0)
        for i, j, z in product(zero_one, repeat=3):
            bit = where(lambda *v: (v[pos] ^ flip ^ int((i, j) != sel)) == z)
            add(self.word, rows[i], col[j, z], bit)
        for j, z in product(zero_one, repeat=2):
            add(self.switch, col[j, z], out[z], all_on if j == sel[1] else 0)
        for z, p in product(zero_one, repeat=2):
            add(self.switch, out[z], parents[p], all_on if z ^ flip == p else 0)
        leaves = {}
        for p, a in product(zero_one, repeat=2):
            fork = self.term()
            add(self.switch, parents[p], fork, where(lambda *v: v[pos+1] == a))
            for color, i in product(zero_one, repeat=2):
                leaf = self.term()
                leaves[p, a, color, i] = [leaf, self.term()]  # redundant data label
                val = where(lambda *v: (v[pos+2] ^ v[4-pos] ^ color) == i)
                add(self.word, fork, leaf, val)
                if not reverse and (p, a, color, i) == (0, 0, 0, 0):
                    self.leak = self.deadcol[0], leaf[1]
        return leaves

    def verify(self, table, defect="none"):
        extra = defaultdict(list)
        data = self.data + (self.badcolor if defect == "color" else [])
        for u, v, k, sign in data:
            if ((table >> k) & 1) == sign:
                extra[u].append((v, all_on))
        if defect in ("parallel", "leak"):
            u, v = getattr(self, defect)
            extra[u].append((v, all_on))
        # Fixed-point reachability. No assumption of acyclicity.
        got = [0] * (self.n + 1)
        got[self.start] = all_on
        todo = deque([self.start])
        while todo:
            u = todo.popleft()
            for v, mask in self.edges[u] + extra[u]:
                new = got[u] & mask & ~got[v]
                if new:
                    got[v] |= new
                    todo.append(v)
        want = where(lambda *v: ((table >> cell(*v[:6])) & 1) == v[-1])
        return got[self.end] ^ want


if __name__ == "__main__":
    check_lifts()
    graph = Graph()
    for sign in zero_one:
        graph.branch(sign)
    full = (1 << 64) - 1
    tables = [0, full] + [base ^ (1 << i) for base in [0, full] for i in range(64)]
    for x in tables:
        assert graph.verify(x) == 0
    print(graph.n, "vertices after contraction,", len(tables) * len(tests),
          "query/setting pairs verified")
    for defect in ("parallel", "leak", "color"):
        for x in tables:
            fail = graph.verify(x, defect)
            if fail:
                i = (fail & -fail).bit_length() - 1
                print("reject", defect, "table", hex(x), "query", tests[i])
                break
        else:
            raise AssertionError(defect)
