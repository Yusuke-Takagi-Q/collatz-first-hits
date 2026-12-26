"""Finite pair counts and checks of the inverse constructions in Section 5."""
from decimal import Decimal, getcontext

getcontext().prec = 40
q = (Decimal(21).sqrt() - 3) / 2
distances = (1, 2, 3, 4, 5, 7, 11, 16, 31)


def branch(d):
    """Return the modulus, left residue, cost, output slope, offset and distance."""
    if d % 2 == 0:
        return 2, 0, 1, 1, 0, d // 2
    if d % 4 == 1:
        return 4, 1, 3, 3, 1, (3 * d + 1) // 4
    return 4, 2, 3, 3, 2, (3 * d - 1) // 4


def lower(d):
    if d == 1:
        return q**2 / 4
    _, _, k, slope, _, e = branch(d)
    assert 0 < e < d
    return q**k * lower(e) / slope


def advance(x, k):
    for _ in range(k):
        x = 3*x + 1 if x % 2 else x // 2
    return x


def check_branches():
    for d in range(1, 257):
        for h, c, k, slope, offset, e in [branch(d)] + ([(8, 4, 4, 3, 2, 0)] if d == 1 else []):
            for j in range(4):
                r = 3**j
                for a in range(r):
                    b = (a-c) * pow(h, -1, r) % r
                    for i in range(3):
                        z = r*i + b
                        x, y = h*z+c, slope*z+offset
                        assert x % r == a
                        assert advance(x, k) == y and advance(x+d, k) == y+e
                        assert y % (r*slope) == (slope*b+offset) % (r*slope)
    print("Branch formulas checked for d=1..256 and all classes through modulus 27.")


def table():
    rows = {d: [] for d in distances}
    layer, seen = {1}, set()
    for n in range(57):
        assert layer.isdisjoint(seen)
        seen.update(layer)
        if n in (32, 48, 56):
            for d in distances:
                num = sum(x+d in seen for x in seen)
                rows[d].append(Decimal(num) / len(seen))
        if n != 56:
            layer = {2*y for y in layer} | {(y-1)//3 for y in layer if y > 4 and y % 6 == 4}
    print("d lower(d) D_32(d)/V_32 D_48(d)/V_48 D_56(d)/V_56")
    for d, values in rows.items():
        print(" & ".join([str(d), f"{lower(d):.6f}"] + [f"{v:.6f}" for v in values]) + r" \\")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    check_branches()
    table()
