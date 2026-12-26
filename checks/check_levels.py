"""Finite consistency checks. Optional --oeis reads local OEIS internal HTML snapshots."""
import argparse
import html
from pathlib import Path
import re
from decimal import Decimal, localcontext

if not __debug__:
    raise RuntimeError("Use Python without -O")


def exponent_set(n):
    values = set()
    for mask in range(1 << (n-1)):
        c = [i for i in range(n-1, 0, -1) if mask >> (i-1) & 1]
        if c and n-c[0] == 2:
            continue
        numerator = 2**n - sum(3**i * 2**e for i, e in enumerate(c)) - 3**len(c)
        x, rem = divmod(numerator, 3**(len(c)+1))
        if not rem:
            values.add(x)
    return values


def shortcut():
    layer = {1}
    full, odd = [], []
    for n in range(52):
        full.append(len(layer))
        if n:
            arrivals = {x for x in layer if x & 1}
            assert len(arrivals) == full[n] - full[n-1]
            if n == 2:
                assert not arrivals
                arrivals = {1}
            if n <= 16:
                assert exponent_set(n) == arrivals
            odd.append(len(arrivals))
        layer = {2*y for y in layer} | {(2*y-1)//3 for y in layer if y > 2 and y%3 == 2}
    assert full[4] == 2 and odd[:2] == [0, 1]
    print("Shortcut first-hit layers through step 51. Exponent sets agree for n=1..16.")
    return {"A060322": (1, full), "A131450": (1, odd)}


def ordinary():
    layer, seen = {1}, set()
    full, odd, gaps = [], [], []
    for n in range(53):
        assert layer.isdisjoint(seen)
        seen.update(layer)
        full.append(len(layer))
        odd.append(sum(x & 1 for x in layer))
        if n:
            assert odd[-1] == full[-1] - full[-2]
        gaps.append(sum(x+1 not in seen for x in seen) - 1)
        assert max(seen) == 2**n
        if n <= 30:
            row = sorted(seen)
            assert gaps[-1] == sum(y-x > 1 for x,y in zip(row, row[1:]))
        if n == 5:
            assert seen == {1, 2, 4, 5, 8, 16, 32} and gaps[-1] == 4
        layer = {2*y for y in layer} | {(y-1)//3 for y in layer if y>4 and y%6 == 4}
    print("Ordinary levels and gap identity through n=52. Sorted gaps agree through n=30.")
    return {"A005186": (0, full), "A176866": (0, odd), "A391769": (0, gaps)}


def compare(path, name, offset, values):
    data = html.unescape(path.read_text())
    parts = re.findall(r'<tt>%[STU] ([0-9, ]+)', data)
    assert parts and int(re.search(r'<tt>%O (\d+),', data).group(1)) == offset
    terms = list(map(int, ''.join(parts).strip(',').split(',')))
    k = min(len(values), len(terms))
    assert k > 0 and terms[:k] == values[:k]
    print(f"{name} matches OEIS n={offset}..{offset+k-1}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oeis", type=Path, help="directory with Axxxxxx.html from each entry's /internal page")
    args = parser.parse_args()
    results = {**shortcut(), **ordinary()}
    with localcontext() as ctx:
        ctx.prec = 60
        q = (Decimal(21).sqrt()-3)/2
        gamma = (Decimal(21).sqrt()+3)/6
        assert abs(q*gamma-1) < Decimal("1e-57")
        assert abs(q*q-3*(1-q)) < Decimal("1e-57")
        print("A176014 names the constant. gamma =", str(gamma)[:19], "...")
    if args.oeis:
        for name, (offset, values) in results.items():
            compare(args.oeis/(name+".html"), name, offset, values)
