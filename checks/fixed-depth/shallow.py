"""Depth-one obstruction and a two-by-two example of the depth-two message.

The depth-two circuit below need only compute the projected family of tests.
An independent path search checks its Boolean outputs on that family.
"""
from collections import Counter, defaultdict
from itertools import product
import sys


bits = (0, 1)
cells = tuple(product(bits, repeat=2))
tests = tuple(product(cells, bits))


def reach(present, s, t):
    graph = defaultdict(set)
    for a, b in present:
        graph[a].add(b)
    stack, seen = [s], {s}
    while stack:
        for b in graph[stack.pop()]:
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return int(t in seen)


def diagonal():
    for x, y in cells:
        arcs = {(1, 2): x, (2, 4): y, (1, 3): 1-x, (3, 4): 1-y}
        assert reach([a for a in arcs if arcs[a]], 1, 4) == (x == y)
    # Vectors of coefficients (bias, x, y) of the two diagonal sums.
    def totals(pair):
        return tuple(map(sum, zip(*((1, x, y) for x, y in pair))))
    assert totals(((0, 0), (1, 1))) == totals(((0, 1), (1, 0))) == (2, 1, 1)
    print("4 tests of the literal paths, diagonal coefficient sums", (2, 1, 1))


def arc(b, part, i, j):
    return ((b, part, i), (b, part+1, j))


def first_gates():
    # A conjunction for each branch, potential pivot and query, read directly
    # from the arc slots. In row-major position k use k+1 copies of a mask.
    for b, (r, c), (i, j) in product(bits, cells, cells):
        yield (("s", (b, 0, r)), ((b, 1, c), (b, 2, 0)),
               arc(b, 2, 0, i), arc(b, 3, i, j), arc(b, 4, j, 0),
               *((arc(b, 0, r, c),) * (1 + 2*r + c)))


def grid(pivot, query, y):
    # All varying raw settings except the table, known to the decoder.
    i, j = query
    out = {}
    for b, (r, c) in product(bits, cells):
        out["s", (b, 0, r)] = int(r == pivot[0])
        out[(b, 1, c), (b, 2, 0)] = int(c == pivot[1])
        out[arc(b, 0, r, c)] = int((y if (r, c) == pivot else r ^ c) == b)
        out[arc(b, 2, 0, r)] = int(i == r)
        out[arc(b, 4, c, 0)] = int(j == c)
        out[(b, 5, 0), "t"] = 1
    return out


def prefixes(wrong_sign):
    gates = list(first_gates())
    masks = {d: {arc(b, 0, *d) for b in bits} for d in cells}
    costs = Counter({d: sum(a in masks[d] for g in gates for a in g) for d in cells})
    assert [costs[d] for d in cells] == [len(bits)*len(cells)*(i+1)
                                          for i in range(len(cells))]
    pivot = min(cells, key=costs.get)
    readers = [g for g in gates if masks[pivot].intersection(g)]
    # Score = twice the number of successful conjunctions + a raw skip - 2.
    skip = arc(1, 0, *pivot)
    wires = sum(map(len, gates)) + len(gates) + 1
    assert len(readers) <= costs[pivot] <= sum(costs.values()) // len(cells)
    assert sum(costs.values()) <= wires
    public = [grid(pivot, q, y) for q, y in tests]
    orders = [sorted(range(len(tests)), key=lambda k: -sum(public[k].get(a, 0) for a in g))
              for g in readers]
    codewords = set()
    ties = 0
    for table in product(bits, repeat=4):
        data = {arc(b, 3, *d): int(table[k] == b)
                for k, d in enumerate(cells) for b in bits}
        inputs = [z | data for z in public]
        scores = []
        for z, (q, y) in zip(inputs, tests):
            traversal = reach([a for a in z if z[a]], "s", "t")
            score = 2*sum(all(z[a] for a in g) for g in gates) + z[skip] - 2
            assert (score >= 0) == traversal == (table[cells.index(q)] == y)
            scores.append(score)
            ties += score == 0
        message = tuple(sum(all(z[a] for a in g) for z in inputs) for g in readers)
        assert message not in codewords
        codewords.add(message)
        # Only public orders and the prefix lengths enter this reconstruction.
        approx = [z[skip] for z in public]
        for size, order in zip(message, orders):
            for k in order[:size]:
                approx[k] += 2
        for i, bit in enumerate(table):
            delta = approx[2*i+1] - approx[2*i]
            assert delta == scores[2*i+1] - scores[2*i]
            decoded = int((-delta if wrong_sign else delta) > 0)
            if decoded != bit:
                print("REJECT depth-two sign", "bit", bit, "difference", delta, "decoded", decoded)
                raise SystemExit(1)
    assert len(codewords) == 16 and ties > 0
    width = len(tests).bit_length()
    assert len(cells)**2 <= width * wires
    print("pivot occurrences", list(costs.values()), "wires", wires,
          "readers", len(readers), "prefix bits", width*len(readers))
    print("distinct depth-two messages", len(codewords), "projected graphs",
          len(codewords)*len(tests), "accepting ties", ties)


if __name__ == "__main__":
    if sys.argv[1:] == ["--wrong-sign"]:
        prefixes(True)
        raise SystemExit("Unexpected success after reversing the score difference")
    assert not sys.argv[1:]
    diagonal()
    prefixes(False)
