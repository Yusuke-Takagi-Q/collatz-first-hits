"""Regenerate all numerical rows with integer counts and 40-digit arithmetic."""
from decimal import Decimal, getcontext

getcontext().prec = 40
q = (Decimal(21).sqrt() - 3) / 2
alpha = Decimal(3) / 4


def row(*values):
    print(" & ".join(f"{x:.6f}" if isinstance(x, Decimal) else str(x)
                     for x in values) + r" \\")


def ordinary():
    layer, seen, thirds = {1}, set(), []
    print("n F_n O_n q^n F_n q^n |S_n|")
    gaps = []
    for n in range(57):
        assert seen.isdisjoint(layer)
        seen.update(layer)
        thirds.append(sum(x % 3 == 2 for x in seen))
        if n in (24, 32, 40, 48, 56):
            size = len(seen)
            pairs = sum(x + 1 in seen for x in seen)
            count = size - pairs - 1
            assert pairs >= thirds[n-4]
            assert count == sum(y - x > 1 for x, y in zip(sorted(seen), sorted(seen)[1:]))
            row(n, len(layer), sum(x % 2 for x in layer), q**n * len(layer), q**n * size)
            gaps.append((n, size, pairs, count, Decimal(pairs) / size, q**n * count))
        layer = {2*y for y in layer} | {(y-1)//3 for y in layer if y > 4 and y % 6 == 4}
    print("n |S_n| D_n G_n D_n/|S_n| q^n G_n")
    for data in gaps:
        row(*data)
    print("q^4/3 =", q**4 / 3)


def shortcut():
    print("k N_k(4) P_k(4) alpha^k P_k N_k/P_k alpha^(k+3) A(k+3)")
    layer = {4}
    for k in range(49):
        if k in (24, 32, 40, 48):
            full, pruned = len(layer), sum(x % 3 != 0 for x in layer)
            row(k, full, pruned, alpha**k * pruned, Decimal(full) / pruned, alpha**(k+3) * full)
        if k < 48:
            layer = {2*y for y in layer} | {(2*y-1)//3 for y in layer if y % 3 == 2}


if __name__ == "__main__":
    ordinary()
    shortcut()
