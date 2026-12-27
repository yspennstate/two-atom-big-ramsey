"""Deterministic finite checks for the LSET024 blind audit."""

from fractions import Fraction
from itertools import product
import resource
import sys


def switches(word):
    return sum(left != right for left, right in zip(word, word[1:]))


def indexed_jumps(mask, width):
    jumps = []
    for left in range(width - 1):
        right = left + 1
        numerator = right
        denominator = width
        while numerator % 2 == 0:
            numerator //= 2
            denominator //= 2
        cut = denominator // 2 - 1 + numerator // 2
        jump = ((mask >> right) & 1) - ((mask >> left) & 1)
        if jump:
            jumps.append((cut, jump))
    return tuple(sorted(jumps))


def word(jumps, descending=False):
    return tuple(jump for _, jump in sorted(jumps, reverse=descending))


def finite_checks():
    mask_count = append_count = 0
    for depth in range(5):
        width = 1 << depth
        full = (1 << width) - 1
        for mask in range(full + 1):
            jumps = indexed_jumps(mask, width)
            opposite = indexed_jumps(full ^ mask, width)
            assert bool(jumps) == (mask not in (0, full))
            assert all(0 <= cut < width - 1 for cut, _ in jumps)
            assert opposite == tuple((cut, -jump) for cut, jump in jumps)
            for descending in (False, True):
                assert switches(word(jumps, descending)) == switches(
                    word(opposite, descending)
                )
            mask_count += 1
        if depth > 3:
            continue
        all_jumps = [indexed_jumps(mask, width) for mask in range(full + 1)]
        for v in range(1, full):
            for d in range(1, full):
                left, right = all_jumps[v], all_jumps[d]
                for descending in (False, True):
                    late = (right[-1][0] < left[0][0] if descending
                            else left[-1][0] < right[0][0])
                    if not late:
                        continue
                    vw, dw = word(left, descending), word(right, descending)
                    if v & d == 0:
                        assert word(all_jumps[v | d], descending) == vw + dw
                        append_count += 1
                    if v & d == d:
                        assert word(all_jumps[v ^ d], descending) == (
                            vw + tuple(-jump for jump in dw)
                        )
                        append_count += 1
    left = indexed_jumps(1, 4)
    right = indexed_jumps(2, 4)
    union = indexed_jumps(3, 4)
    assert (1, -1) in left and (1, 1) in right
    assert union == ((0, -1),)
    assert indexed_jumps(1, 2) == ((0, -1),)
    assert indexed_jumps(2, 2) == ((0, 1),)
    assert indexed_jumps(1 | 1, 2) == indexed_jumps(1 & ~2, 2) == ((0, -1),)
    return mask_count, append_count


def cylinder(prefix, skip_first):
    prefixes = (f"0{prefix}", f"1{prefix}") if skip_first else (prefix,)
    return tuple(
        Fraction(int(code, 2) + offset, 1 << len(code))
        for code in prefixes for offset in (0, 1)
    )


def modify(left, right, remove=False):
    """Combine indicator changes at sorted dyadic endpoints."""
    left_endpoints, right_endpoints = set(left), set(right)
    in_left = in_right = inside = False
    endpoints = []
    for endpoint in sorted(left_endpoints | right_endpoints):
        in_left ^= endpoint in left_endpoints
        in_right ^= endpoint in right_endpoints
        new_inside = (in_left and not in_right) if remove else (in_left or in_right)
        if new_inside != inside:
            endpoints.append(endpoint)
        inside = new_inside
    return tuple(endpoints)


def endpoint_jumps(endpoints):
    jumps = []
    for i, endpoint in enumerate(endpoints):
        if 0 < endpoint < 1:
            cut = endpoint.denominator // 2 - 1 + endpoint.numerator // 2
            jumps.append((cut, 1 if i % 2 == 0 else -1))
    return tuple(sorted(jumps))


def fixture(k, skip_first):
    depth = (2 * k).bit_length()
    region_prefixes = [format(i, f"0{depth}b") for i in range(2 * k + 1)]
    return [
        (cylinder(prefix, skip_first),
         cylinder(prefix + "0" * (2 * i + 1) + "10", skip_first))
        for i, prefix in enumerate(region_prefixes)
    ]


def make_base(regions):
    base = ()
    for region in regions:
        base = modify(base, region)
    return base


def checked_late(base, pieces):
    previous = max(cut for cut, _ in endpoint_jumps(base))
    for piece in pieces:
        jumps = endpoint_jumps(piece)
        assert jumps[0][0] > previous
        assert (jumps[0][1], jumps[-1][1], switches(word(jumps))) == (1, -1, 1)
        previous = jumps[-1][0]


def adaptive_check(k, skip_first):
    regions = fixture(k, skip_first)
    pairs = [(regions[2 * i], regions[2 * i + 1]) for i in range(k - 1)]
    base = make_base([pair[0][0] for pair in pairs] + [regions[-2][0]])
    checked_late(base, [entry[1] for pair in pairs for entry in pair])
    colors = set()
    for bits in product((0, 1), repeat=k - 1):
        current = base
        for bit, ((_, inside), (_, outside)) in zip(bits, pairs):
            before = word(endpoint_jumps(current))
            remove = (before[-1] != -1) == bit
            current = modify(current, inside if remove else outside, remove)
            after = word(endpoint_jumps(current))
            assert switches(after) == switches(before) + 1 + bit
        colors.add(switches(word(endpoint_jumps(current))) % k)
    assert colors == set(range(k))
    return 1 << (k - 1)


def fixed_check(k, skip_first):
    regions = fixture(k, skip_first)
    positive = regions[:k]
    alternating = regions[k:2 * k - 1]
    base = make_base([item[0] for item in alternating[::2]] + [regions[-2][0]])
    checked_late(base, [entry[1] for entry in positive + alternating])
    counts = []
    for u in range(k):
        current = base
        for _, piece in positive[:k - u]:
            current = modify(current, piece)
        for i, (_, piece) in enumerate(alternating[:u]):
            current = modify(current, piece, remove=i % 2 == 0)
        counts.append(switches(word(endpoint_jumps(current))))
    assert counts == [counts[0] - u for u in range(k)]
    assert {count % k for count in counts} == set(range(k))
    return len(counts)


def boundary_slopes():
    cases = 0
    for initial, first, last in product((-1, 1), repeat=3):
        block = (first, last)
        initial_boundary = initial != first
        same_boundary = last != first
        for k in range(1, 13):
            counts = []
            for u in range(k):
                suffix = tuple(
                    (-1) ** (i + 1) * sign for i in range(u) for sign in block
                )
                joined = (initial,) + block * (k - u) + suffix
                predicted = (
                    initial_boundary + k * switches(block) + (k - 1) * same_boundary
                    + u * (1 - 2 * same_boundary)
                )
                assert switches(joined) == predicted
                counts.append(predicted % k)
                cases += 1
            assert set(counts) == set(range(k))
    return cases


def main():
    print("seed=none (deterministic)")
    masks, appends = finite_checks()
    print(f"depths=0..4 masks={masks} support_and_complement=PASS")
    print(f"depths=0..3 separated_appends={appends} ascending_and_descending=PASS")
    print("union_and_difference_side_condition_counterexamples=PASS")
    adaptive = fixed = 0
    for skip_first, k in product((False, True), range(1, 8)):
        adaptive += adaptive_check(k, skip_first)
        fixed += fixed_check(k, skip_first)
    print(f"k=1..7 clopen_models=2 adaptive_paths={adaptive} fixed_witnesses={fixed} PASS")
    print(f"k=1..12 abstract_boundary_cases={boundary_slopes()} both_slopes=PASS")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"peak_rss_kib={rss // 1024 if sys.platform == 'darwin' else rss}")


if __name__ == "__main__":
    main()
