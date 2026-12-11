"""Independent exhaustive verification of the fixed-area optimizer."""
import importlib.util
from itertools import accumulate, combinations_with_replacement
from pathlib import Path

source = Path(__file__).with_name("optimizer.py")
spec = importlib.util.spec_from_file_location("optimizer", source)
solver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(solver)


def below(h):
    """Ordinary prefix table indexed by the last step height."""
    counts = [1]
    for x in h:
        counts = list(accumulate(counts + [0] * (x + 1 - len(counts))))
    return sum(counts)


def exhaustive(k, a):
    best = {}
    shapes = list(combinations_with_replacement(range(a + 1), k))
    for shape in shapes:
        n = below(shape)
        assert n == solver.count_paths(shape)
        if k + a <= 9:
            assert n == sum(all(x <= y for x, y in zip(other, shape)) for other in shapes)
        s = sum(shape)
        best[s] = min(best.get(s, n), n)
    for area, minimum in best.items():
        n, shape = solver.minimize(k, a, area)
        assert len(shape) == k and sum(shape) == area
        assert all(0 <= x <= a for x in shape) and tuple(sorted(shape)) == shape
        assert below(shape) == n == minimum, (k, a, area, shape, minimum)
    return len(shapes), len(best)


def main():
    shapes = areas = 0
    for k in range(9):
        for a in range(9):
            d, s = exhaustive(k, a)
            shapes += d
            areas += s
    print(f"Exhaustive 0..8 rectangles: {shapes:,} boundaries, {areas:,} endpoint/area comparisons")
    for a in range(101):
        for s in range(2 * a + 1):
            l, u = max(0, s - a), s // 2
            x = l if 3 * (l + u) + 1 <= 2 * s else u
            trial = solver.count_paths((x, s - x))
            assert trial == min(solver.count_paths((i, s-i)) for i in range(l, u+1))
    print("Two-row formula checked for every area at heights 0..100")
    for k, a, s in [(3, 8, 12), (4, 7, 15), (4, 10**18, 2500000000000000005)]:
        minimum, shape = solver.minimize(k, a, s)
        print(f"k={k}, a={a}, area={s}: {shape}, minimum={minimum}")


if __name__ == "__main__":
    main()
