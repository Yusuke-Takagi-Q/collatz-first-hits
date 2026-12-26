"""Finite tests for the change of root and last-tick identity in proof.md §5."""
from collections import Counter


def levels(root, depth):
    row = [(root, 0)]
    for n in range(depth + 1):
        by_count = [set() for _ in range(n + 2)]
        for label, j in row:
            by_count[j].add(label)
        assert len({y for y, _ in row}) == len(row)
        yield by_count
        row = [(2*y, j) for y, j in row] + [
            ((2*y - 1)//3, j+1) for y, j in row if y % 3 == 2
        ]


def discrepancy(labels, modulus):
    counts = Counter(y % modulus for y in labels)
    return [modulus * counts[r] - len(labels) for r in range(modulus)]


def check(depth=14):
    shifts = identities = 0
    for x in range(-8, 9):
        tree = list(levels(x, depth + 1))
        for n in range(depth + 1):
            for j in range(n + 1):
                leaves = tree[n][j]
                for t in (-2, -1, 1, 2):
                    moved = list(levels(x + 3**j * t, n))[-1][j]
                    assert moved == {y + 2**n * t for y in leaves}
                    shifts += 1
                one = discrepancy(leaves, 3)
                for d in range(1, 5):
                    m = 3**d
                    fine = discrepancy(leaves, 3*m)
                    new = discrepancy(tree[n+1][j+1], m)
                    old = discrepancy(tree[n][j+1], m)
                    for r in range(2, 3*m, 3):
                        s = ((2*r-1)//3) % m
                        # Without q^n weights, the coefficient 4 becomes 3.
                        assert fine[r] == 3*new[s] - 3*old[s*((m+1)//2) % m] + one[2]
                        identities += 1
    print(f"{shifts} root shifts and {identities} last-tick identities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check()
