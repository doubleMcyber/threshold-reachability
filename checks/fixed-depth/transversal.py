"""Test the path-option selection lemma with integer bit sets and minimal obstructions."""
from itertools import combinations, combinations_with_replacement
from random import Random
from sys import argv


def solutions(families, used=0):
    if not families:
        yield ()
    else:
        for path in families[0]:
            if not path & used:
                for rest in solutions(families[1:], used | path):
                    yield (path,) + rest


def avoidance(families, n, bound):
    # Use the exact smallest number of vertices hitting options in each sublist.
    for length in range(1, len(families)+1):
        for sub in combinations(families, length):
            options = set().union(*sub)
            if any(bin(f).count("1") <= 2*bound*(length-1) and
                   all(f & path for path in options) for f in range(1 << n)):
                return False
    return True


def certify_failure(families, bound):
    for j in range(1, len(families)+1):
        minimal = next((a for a in combinations(families, j)
                        if next(solutions(a), None) is None), None)
        if minimal is not None:
            break
    assert minimal
    covers = list(solutions(minimal[:-1]))
    assert covers
    exposed = {len(minimal)-1}
    forbidden, step = 0, 0
    while True:
        x = next((p for i in sorted(exposed) for p in minimal[i] if not p & forbidden), None)
        if x is None:
            assert bin(forbidden).count("1") <= 2*bound*(len(exposed)-1)
            assert all(forbidden & p for i in exposed for p in minimal[i])
            return step
        def blocks(r):
            return tuple((i, p) for i, p in enumerate(r) if x & p)
        y = min(map(blocks, covers), key=len)
        assert y and all(i not in exposed for i, _ in y)
        covers = [r for r in covers if blocks(r) == y]
        step += 1
        forbidden |= x
        for i, path in y:
            exposed.add(i)
            forbidden |= path
        assert step <= len(exposed)-1


def run(broken):
    # Two paths can share the same bottleneck even with many options.
    trap = ((3, 5, 9), (17, 33, 65))
    assert not avoidance(trap, 7, 2)
    if broken:
        assert next(solutions(trap), None) is not None, trap
    vertices = (1, 2, 4, 8)
    classes = [s for size in range(1, 5) for s in combinations(vertices, size)]
    tests = list(combinations_with_replacement(classes, 3))
    failed, depth = 0, 0
    for f in tests:
        if next(solutions(f), None) is None:
            failed += 1
            depth = max(depth, certify_failure(f, 1))
            assert not avoidance(f, 4, 1)
    print("singleton options", len(tests), "obstructions", failed, "longest blocker chain", depth)
    rnd = Random(721)
    all_opts = [x for x in range(1, 1 << 10) if bin(x).count("1") <= 2]
    dense = tuple(all_opts)
    witnessed, sufficient, chains = 0, 0, 0
    for j in range(150):
        if j % 2 == 0:
            f = tuple(tuple(sorted(rnd.sample(all_opts, 36))) for _ in range(3))
        else:
            f = tuple(tuple(rnd.sample(all_opts[:14], 2)) for _ in range(3))
        good = next(solutions(f), None) is not None
        passed = avoidance(f, 10, 2)
        assert not passed or good
        sufficient += passed
        if not good:
            witnessed += 1
            chains = max(chains, certify_failure(f, 2))
    assert avoidance((dense, dense, dense), 10, 2) and sufficient and witnessed
    print("mixed options", 150, "sufficient", sufficient, "obstructions", witnessed,
          "longest blocker chain", chains)


if __name__ == "__main__":
    assert argv[1:] in ([], ["--count-only"])
    run(len(argv) > 1)
