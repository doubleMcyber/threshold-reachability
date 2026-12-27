"""An unrestricted exact depth-five DAG for all directed graphs on four vertices."""

from itertools import product


def reachable(edges):
    seen, todo = {1}, [1]
    while todo:
        i = todo.pop()
        for j in range(1, 5):
            if j not in seen and edges[i, j]:
                seen.add(j)
                todo.append(j)
    return int(4 in seen)


def circuit(e):
    # Subscripts i in {2,3}. Levels 1 and 2 are signed copies even
    # with all arcs independent. The two e[1,i] terms are separate uses.
    p = {i: int(e[1, i] >= 1) for i in (2, 3)}
    q = {i: int(-e[1, i] >= 0) for i in (2, 3)}
    f = {i: int(p[i] - q[i] + 3*e[1, i] - 2*e[1, i] >= 2) for i in (2, 3)}
    j = {i: int(f[i] + p[i] + e[1, i] >= 3) for i in (2, 3)}
    # A shared j signal, level-one skips and raw reads into level four.
    short = {i: int(j[i] + e[i, 4] >= 2) for i in (2, 3)}
    long = {i: int(j[i] - q[i] + e[i, 5-i] + e[5-i, 4] >= 3) for i in (2, 3)}
    # Raw skip and separate signed terms from the first layer.
    score = e[1, 4] + sum(short.values()) + sum(long.values()) + p[2] + q[2] - 2
    return score, j, short, long


arcs = list(product(range(1, 5), repeat=2))
count = 0
for bits in product((0, 1), repeat=16):
    e = dict(zip(arcs, bits))
    score, j, short, long = circuit(e)
    assert int(score >= 0) == reachable(e)
    count += int(score >= 0)
print("4 vertices, 16 arcs including loops, 65536 graphs, reachable", count)
print("13 gates, 4+8+6+4+8+7 = 37 incoming occurrences before merging")

# The mask and word arcs below implement [w=y]. No other arcs are set.
# At w=0 an output-only list drops short[2]. At w=1 that gate is required.
for w in (0, 1):
    rows = []
    for y in (0, 1):
        e = dict.fromkeys(arcs, 0)
        e[1, 2], e[1, 3], e[2, 4], e[3, 4] = y, 1-y, w, 1-w
        rows.append(circuit(e))
        assert reachable(e) == (w == y)
    if w == 0:
        assert rows[0][2][2] == rows[1][2][2] == 0
        assert rows[0][1][2] != rows[1][1][2]
    diff = rows[1][0] - rows[0][0]
    assert int(diff > 0) == w
    bad = diff - (rows[1][2][2] - rows[0][2][2])
    if w == 1:
        assert bad == 0 and int(bad > 0) != w
    print("w", w, "scores", [r[0] for r in rows], "difference", diff,
          "omitting short[2]", bad)
