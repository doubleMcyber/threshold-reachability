"""Depth-five decoder challenge. Integer affine tests, zero accepted.

The table family is a local instance of the last cut, not all graphs.
Each gate is (level, cutoff, [(sender,weight),...]); occurrence indices matter.
"""
from collections import Counter
from itertools import product
import sys

B = (0, 1)
gates = {}


def gate(name, level, cutoff, *terms):
    assert name not in gates
    assert level == 1 + max(gates[s][0] if s in gates else 0 for s, _ in terms)
    gates[name] = level, cutoff, terms


gate("p", 1, 1, ("z1", 1))
for s in ("v", "w", "z1", "a", "b", "e0", "e1"):
    gate("n" + s, 1, 0, (s, -1))
gate("f", 2, 1, ("p", 2), ("nz1", -1), ("z1", -1))
gate("mix", 2, 1, ("p", 1), ("nv", -1))
gate("g0", 2, 2, ("x0", 1), ("nw", 1))
gate("g1", 2, 1, ("x1", 1), ("nw", -1))
gate("ma", 2, 0, ("na", -1))
gate("mb", 2, 0, ("nb", -1))
gate("multi", 2, 0, ("ne0", -1), ("ne1", -1))
gate("val", 3, 1, ("g0", 1), ("g1", 1))
gate("jy", 3, 2, ("f", 1), ("z1", 1), ("nz1", -1))
gate("guard", 3, 3, ("mix", 1), ("ma", 1), ("mb", 1), ("multi", 1))
gate("both", 3, 3, ("f", 1), ("ma", 1), ("mb", 1))
gate("other", 3, 2, ("f", 3), ("ma", -1), ("mb", -1))
gate("cancel", 3, 2, ("f", 1), ("nz1", 1), ("w", 1))
sources = dict(core="jy", raw="z1", early="p", folded="f",
               pair="both", rest="other")
for name, s in sources.items():
    gate(name, 4, 2, (s, 1), ("val", 1))
gate("hidden", 4, 1, ("guard", 1))
gate("free", 4, 1, ("cancel", 1))
gate("out", 5, 11, *((s, 2) for s in sources), ("z0", 11), ("p", 2),
     ("val", -1), ("guard", 11), ("hidden", -11), ("free", 1), ("w", -1))


def run(data, v, w, a, b, z0, z1, e0=0, e1=0):
    r = dict(v=v, w=w, a=a, b=b, z0=z0, z1=z1, e0=e0, e1=e1,
             x0=data[0], x1=data[1])
    for name, (_, threshold, terms) in gates.items():
        score = sum(r[s] * weight for s, weight in terms) - threshold
        r[name] = int(score >= 0)
    r["score"] = score
    return r


def cube_check():
    # Boolean support, computed by flips without reading the affine coefficients.
    coords = ("v", "w", "a", "b", "z0", "z1", "e0", "e1")
    rows = {t: run((0, 1), *t) for t in product(B, repeat=len(coords))}

    def support(name, fixed):
        out = set()
        for t, r in rows.items():
            if any(t[coords.index(s)] != value for s, value in fixed.items()):
                continue
            for i, s in enumerate(coords):
                if s in fixed or t[i]:
                    continue
                if r[name] != rows[t[:i] + (1,) + t[i + 1:]][name]:
                    out.add(s)
        return out

    layer = lambda i: [s for s, g in gates.items() if g[0] == i]
    assert all(len(support(s, {})) == 1 for s in layer(1))
    pre = {s: support(s, {}) for s in layer(2)}
    assert pre["mix"] == {"v", "z1"}
    assert pre["multi"] == {"e0", "e1"}
    assert {s for s in pre if len(pre[s]) > 1} == {"mix", "multi"}
    after = dict(v=0, e0=0, e1=0)
    post = {s: support(s, after) for s in layer(2)}
    assert post["mix"] == post["multi"] == set()
    assert all(len(s) <= 1 for s in post.values())
    assert support("cancel", after) == {"w"}
    assert support("guard", after) == set()
    # Use 98 V bits for N=256. v first, w last, all intervening bits ignored.
    # Ascending mix contribution and then lexicographic order gives rank V.
    # At the next stage all pivot tests have constant word part on the class.
    K = 256 ** 6
    tsize = (1 << 98) // (2 * K)
    assert tsize == 2 * K
    for v, w in product(B, repeat=2):
        rank = (v << 97) + w
        tag = (2 * K * rank) // (1 << 98)
        ybin = K * (rank % tsize) // tsize
        assert (tag == 0 and ybin == 0) == (v == 0)
    assert (K * 2) // tsize == 1  # the next word is in the next bin
    # A record tested at just z1=0 cannot distinguish the two functions.
    by_z = [tuple(run((0, 1), v, 0, 0, 0, 1 - z, z)["mix"] for v in B)
            for z in B]
    assert by_z == [(0, 0), (0, 1)]
    print("mix at z1=0,1 on v=0,1:", by_z, "T-class size", tsize,
          "Y-bin size", tsize // K)

    for cut, fixed in [(1, {}), (2, after)]:
        ids, counts = set(), Counter()
        for dst, (level, _, terms) in gates.items():
            if level <= cut:
                continue
            for idx, (s, weight) in enumerate(terms):
                if s in gates and gates[s][0] > cut:
                    continue
                dep = support(s, fixed)
                if dep:
                    assert len(dep) == 1 and (dst, idx) not in ids
                    ids.add((dst, idx))
                    counts[next(iter(dep))] += 1
        print("cut", cut, "nonconstant occurrences", len(ids), sorted(counts.items()))
        assert ("out", len(sources)) in ids  # z0 skip
        assert counts["z1"] > 1 and sum(counts.values()) == len(ids)
        if cut == 2:
            assert all((n, 0) in ids for n in ("raw", "early", "folded"))


def table_prefix(name, truth, known, keys, full):
    # Encoder sees truth. Decoder gets only the integer 'count' and known signals.
    terms = [(s, w) for s, w in gates[name][2] if s in known]
    assert terms
    z = len(terms)
    bits = {k: tuple(known[s][k] for s, _ in terms) for k in keys}
    weights = [w for _, w in terms]

    def value(t):
        return sum(x * w for x, w in zip(t, weights))

    if full:
        order = sorted(product(B, repeat=z), key=lambda t: -value(t))
        unknown = [(s, w) for s, w in gates[name][2] if s not in known]
        offsets = {sum(truth[k][s] * w for s, w in unknown) - gates[name][1]
                   for k in keys}
        assert len(offsets) == 1
        count = sum(value(t) + next(iter(offsets)) >= 0 for t in order)
        assert count.bit_length() <= z + 1
        accepted = set(order[:count])
        decoded = {k: int(bits[k] in accepted) for k in keys}
    else:
        order = sorted(keys, key=lambda k: -value(bits[k]))
        count = sum(truth[k][name] for k in keys)
        decoded = {k: int(k in order[:count]) for k in keys}
    assert all(decoded[k] == truth[k][name] for k in keys)
    return decoded


def check(data, trust_word=False):
    keys = list(product(B, repeat=5))  # v,w,a,b,y
    truth = {k: run(data, *k[:4], 1 - k[4], k[4]) for k in keys}
    for (v, w, a, b, y), r in truth.items():
        assert r["score"] == 10 * data[w] * y - 9 * y - data[w]
        assert r["out"] == (data[w] == y) == (r["score"] == 0)
    known = {}
    for s in truth[keys[0]]:
        if s == "score" or (s in gates and gates[s][0] > 1):
            continue
        column = {k: truth[k][s] for k in keys}
        if len(set(column.values())) > 1:
            assert any(all(column[k] == k[i] ^ flip for k in keys)
                       for i, flip in product(range(5), B))
            known[s] = column
    for name, (level, _, terms) in gates.items():
        if level not in (2, 3):
            continue
        varying = len({truth[k][name] for k in keys}) > 1
        named = any(s in known for s, _ in terms)
        assert named or not varying
        if named and (level == 3 or varying):
            known[name] = table_prefix(name, truth, known, keys, True)

    def feeders_change(name, key):
        return any(s in known and known[s][key + (0,)] != known[s][key + (1,)]
                   for s, _ in gates[name][2])

    def recipients(modes):
        return {n for n, g in gates.items() if g[0] == 4 and any(
            feeders_change(n, (0, 0, a, b)) for a, b in modes)}

    keep = recipients(list(product(B, repeat=2)))
    assert keep == set(sources)
    assert keep - recipients([(0, 0)]) == {"pair"}
    outside = {n for n, g in gates.items() if g[0] == 4} - keep
    chosen = []
    for w, a, b in product(B, repeat=3):
        if trust_word:
            v = 1
        else:
            v = next(v for v in (1, 0) if not any(
                feeders_change(name, (v, w, a, b)) for name in outside))
            assert (v == 0) == (a == b == 1)
        chosen.extend((v, w, a, b, y) for y in B)
    for name in sorted(keep):
        known[name] = table_prefix(name, truth, known, chosen, False)

    def difference(key, omit=()):
        return sum(weight * (known[s][key + (1,)] - known[s][key + (0,)])
                   for s, weight in gates["out"][2] if s in known and s not in omit)

    for k in chosen[::2]:
        diff = difference(k[:4])
        expected = truth[k[:4] + (1,)]["score"] - truth[k]["score"]
        if trust_word and int(diff > 0) != data[k[1]]:
            print("REJECT unchecked word", k[:4], "expected", expected, "got", diff)
            raise SystemExit(1)
        assert diff == expected
        assert int(diff > 0) == data[k[1]]
    if data != (0, 1):
        return
    print("reference recipients", sorted(keep), "omitted", sorted(outside))
    assert all(truth[(0, 0, a, b, y)][name] == 0
               for name in keep for a, b, y in product(B, repeat=3))
    key = (0, 1, 1, 1)
    assert difference(key) == 1
    assert difference(key, keep) == -9
    print("reject reference-output-only list: expected +1, got", difference(key, keep))
    for name in ("core", "raw", "early", "folded", "pair"):
        assert difference(key, {name}) == -1
        print("reject omission", name, "expected +1, got -1")
    key = (0, 0, 1, 1)
    assert difference(key) == -9 and difference(key, {"z0"}) == 2
    print("reject omitted raw output skip: expected -9, got +2")
    # A forced off-class query is outside 'chosen'. Evaluate its actual inputs,
    # then delete the omitted B contributions as an unsafe decoder would do.
    r0, r1 = (truth[(1, 0, 1, 1, y)] for y in B)
    broken = sum(weight * (r1[s] - r0[s]) for s, weight in gates["out"][2]
                 if s not in outside)
    assert broken == 2 and r1["score"] - r0["score"] == -9
    print("reject unchecked off-class word: expected -9, got +2")
    assert int(difference((0, 1, 1, 1)) < 0) != data[1]
    print("reject reversed decision sign at a zero accepting score")


if __name__ == "__main__":
    if sys.argv[1:] == ["--trust-word"]:
        check((0, 1), trust_word=True)
        raise SystemExit("Unexpectedly decoded with an unchecked word")
    assert not sys.argv[1:]
    print("gates", len(gates), "wires", sum(len(g[2]) for g in gates.values()))
    cube_check()
    for data in product(B, repeat=2):
        check(data)
    print("all four two-bit tables, 128 full-domain rows, 32 decoded queries pass")
