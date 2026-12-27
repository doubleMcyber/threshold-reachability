"""Exact inequalities for mixed rank cutoffs and a routed entropy computation."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv


def group(rows, key):
    out = defaultdict(list)
    for r in rows:
        out[key(r)].append(r)
    return out


def split_cutoffs(flag):
    # The minus sign for Z makes a cutoff at 4*z+1. A split class can
    # be found using Z chosen after V. A single fixed Z is insufficient.
    vs, zs = list(range(1024)), list(range(64))
    sets = 0
    for multiplier in (3, 5, 7, 11, 37):
        bins = multiplier if flag == "--one-cutoff" else multiplier*len(zs)
        parts = group(vs, lambda v: bins*v//len(vs))
        split = set()
        for z in zs:
            cut = 4*z+1
            hits = [k for k, part in parts.items() if min(part) < cut <= max(part)]
            assert len(hits) <= 1
            split.update(hits)
        prob = F(sum(len(parts[k]) for k in split), len(vs))
        assert prob <= F(2, multiplier), (multiplier, prob, bins)
        sets += len(split)
    print("mixed ranks: 320 shifted cutoffs,", sets, "distinct split bins")


def ip(u, v):
    return bin(u & v).count("1") % 2


def tree(u, v):
    a = ip(u[0], v[0])
    return a, ip(u[a+1], v[a+1])


def exponent(values):
    # 2^(number of rows * empirical entropy), evaluated as a rational.
    count = Counter(values)
    m = sum(count.values())
    return F(m**m, prod(q**q for q in count.values()))


def fiber_check(flag):
    strings = tuple(product(range(4), repeat=3))
    # One tag on the V half of all nodes. The second record may use U.
    def tag(u, v):
        if flag == "--tag-uses-u":
            return tree(u, v)
        return (4*v[0]+3*v[1]-5*v[2])//9
    def second(u, v):
        return (ip(u[0], v[1])+ip(u[2], v[0])+v[2]) % 2

    uid = {u: group(strings, lambda v: tag(u, v)) for u in strings}
    baseline = uid[(0, 0, 0)]
    assert all(cl == baseline for cl in uid.values()), "V-fiber depends on U"
    # Evaluate E4 for every conditional input law, including lopsided masses.
    walsh, mass_reached, relax = 0, F(0), F(0)
    for ts in baseline.values():
        for i in range(3):
            for vs in group(ts, lambda v: v[:i]).values():
                counts = Counter(v[i] for v in vs)
                keep = {x: c for x, c in counts.items() if 2*c <= len(vs)}
                lhs = sum(sum(c*(-1)**ip(u, x) for x, c in keep.items())**2 for u in range(4))
                assert lhs == 4*sum(c*c for c in keep.values())
                walsh += 1
                # The cost d_i may depend on the earlier V prefix, so test
                # path weighting for every prefix and not just total mass.
                if i == 0:
                    continue
                for v in vs:
                    pop = sum(tree(u, v)[0] == i-1 for u in strings)
                    assert pop == 32 if v[0] else pop == 64*(i == 1)
                    if v[0]:
                        bias = F(sum(abs(sum(c*(-1)**ip(ui, x) for x, c in counts.items()))
                                     for ui in range(4)), 4*len(vs))
                        actual = F(sum(abs(sum(c*(-1)**ip(u[i], x) for x, c in counts.items()))
                                       for u in strings if tree(u, v)[0] == i-1), len(vs)*64)
                        assert actual == bias/2
                        mass_reached += actual
                        relax += bias
    assert 2*mass_reached == relax and relax
    # Earlier-information inequality for the actual second node.
    n, missed, total, strict = 0, 0, 0, 0
    for u, tagparts in uid.items():
        for vs in tagparts.values():
            before = exponent(tree(u, v) for v in vs)
            roots = exponent(tree(u, v)[0] for v in vs)
            children = F(1)
            for (_, prefix), cell in group(vs, lambda v: (tree(u, v)[0], v[:1+tree(u, v)[0]])).items():
                children *= exponent(tree(u, v)[1] for v in cell)
            assert before >= roots*children
            strict += before > roots*children
            cost = F(1)
            for part in group(vs, lambda v: second(u, v)).values():
                leaves = Counter(tree(u, v) for v in part)
                m = len(part)
                h = exponent(tree(u, v) for v in part)
                assert h <= len(leaves)**m
                miss = 4-len(leaves)
                assert (F(4**m, 1)/h)**4 >= 2**(m*miss)
                missed += miss*m
                total += 4*m
                cost *= h
            assert before <= 2**len(vs)*cost
            n += 1
    assert strict > 0
    print("conditional square identities", walsh, "record classes", n,
          "strict prefix losses", strict, "missed mass", F(missed, total))


if __name__ == "__main__":
    assert argv[1:] in ([], ["--one-cutoff"], ["--tag-uses-u"])
    split_cutoffs(argv[-1])
    fiber_check(argv[-1])
