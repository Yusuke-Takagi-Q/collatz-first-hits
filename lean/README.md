# Building and auditing the proofs

Use Lean **4.36.0** (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Git, elan, Python 3.10 or later, a POSIX shell and the standard `patch` utility. Budget several GB for mathlib and the build products. Both proof trees use the Lean toolchain selected by [lean-toolchain](../lean-toolchain).

## Build from source

From the repository root run

```sh
sh lean/build.sh
```

This fetches [Bobčík's repository](https://github.com/bbobcik/math/tree/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked) at the fixed commit, uses its Lake manifest to fetch [singletaps C′](https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), requests cache entries, and builds `Profile.Limit`. It prints and retains a new temporary directory. To use two additional checkers, run `sh lean/build.sh --extra`. Pass `--jobs 2` to limit concurrent local module builds.

For an already prepared checkout at the same revisions, from the repository root record the path to the driver. Substitute the path of that checkout for `$MARKED` below. The working directory must contain `Profile/`, `Marked/` and the populated `.lake/packages/`.

```sh
driver="$PWD/lean/verify.py"
work="$(mktemp -d)"
cd "$MARKED"
lake env python3 -B "$driver" shortcut --build "$work/shortcut" --extra
lake env python3 -B "$driver" ordinary --build "$work/ordinary" --extra
```

The driver requires a new output directory for each run. The recorded runs reused the pinned dependencies already built on macOS arm64 and ran the driver with their Lean search path. All local proof modules were rebuilt in fresh directories with warnings treated as errors. Each branch runs `leanexport` on the named results and inspects the transitive export for theorem values and axioms. It then invokes `leanchecker --from-export`. The `--extra` option also runs `con-ron --verified` and `con-leche --verified`.

## Replay an export

Each build writes both `NAME.ndjson` and `NAME.ndjson.gz`. From the repository root, given the directory printed by the build as `$work`, run

```sh
python3 -B lean/verify.py ordinary --replay "$work/ordinary/ordinary.ndjson.gz" --extra
python3 -B lean/verify.py shortcut --replay "$work/shortcut/shortcut.ndjson.gz" --extra
```

Replay needs the Lean toolchain and the compressed exports. It checks the declarations encoded in the files. To check correspondence with the sources, use the source build above. Separate the two environments. The ordinary branch changes the definitions of several internal declarations with the same Lean names as those in the shortcut branch.

| Tree | Entry module | Local modules | Theorem proofs requested | Declarations reported by each extra checker |
|---|---|---:|---:|---:|
| Ordinary and gaps | [OrdinaryResults](ordinary/OrdinaryResults.lean) | 144 | 21 | 26,177 |
| Shortcut | [Target060322](shortcut/Target060322.lean) | 4 | 13 | 26,881 |

The theorem lists are in [verify.py](verify.py). Multiple theorems describe intermediate results and the same limits in different notation. All three checkers accepted the two exports in the recorded runs. The axiom sets contained only `propext`, `Classical.choice` and `Quot.sound`.

## Reading the two developments

### Ordinary time and gaps

1. The [source manifest](ordinary/sources.json) specifies the 126 upstream files copied into the working directory. After checking the hashes, the driver applies the [46-file patch](ordinary/ordinary.patch) with zero fuzz, adds [OrdinaryBase](ordinary/OrdinaryBase.lean) and [OrdinaryBias](ordinary/OrdinaryBias.lean), and rewrites imports within this group under `Ord.`. The resulting 128 modules are available for inspection in `ordinary/Ord/` in the build output. The key signed estimate is in the modified `Ord/Marked/Uniform.lean`. [The change index](ordinary/law-map.md) gives the exact statements and all patch locations.
2. [Slices](ordinary/Slices.lean), [Classes](ordinary/Classes.lean) and [Level](ordinary/Level.lean) translate roots, lift ternary classes and convert fixed shortcut depth to ordinary cost. [Positive](ordinary/Positive.lean) and [ClockLimit](ordinary/ClockLimit.lean) prove positivity and the normalized limit at four.
3. [Visits](ordinary/Visits.lean) proves first-hit and cumulative limits, including all fixed ternary residue classes. [OEIS](ordinary/OEIS.lean) and [A176014](ordinary/A176014.lean) connect the results to natural-number statements.
4. [Rays](ordinary/Rays.lean), [Separate](ordinary/Separate.lean) and [Oscillation](ordinary/Oscillation.lean) prove convergence for pairs of affine forms. [Gap](ordinary/Gap.lean) removes the final run and proves the gap ratio. [Results](ordinary/Results.lean) collects the constants and limits. [Adjacency](ordinary/Adjacency.lean) gives the four-step injection. [FixedDistance](ordinary/FixedDistance.lean) adds a disjoint three-step family to improve the lower bound to $q^2/4$. The contraction of oscillation is an asymptotic argument with no claimed geometric rate in the deadline.

### Theorem 1.2 of Gaps

These four declarations are in the namespace `Ordinary.FixedDistance`. The variable `d` is the distance. The variable `j` is the exponent of the modulus and `a` is the class of the left endpoint.

| Declaration | Meaning |
|---|---|
| `limit` | The normalized count $3^j q^n D_n(d;j,a)$ tends to `mass j a d`. |
| `uniform_lower` | For each positive $d$ this mass is bounded below by a positive constant independent of $j,a$. |
| `positive_pair_limit` | The unrestricted pair count divided by the number of starts reaching one by the same deadline tends to a positive limit. |
| `adjacent_lower` | Every limit of the adjacent-pair proportion is at least $q^2/4$. |

Here `mass j a d` equals $B m_{j,a}(d)$ in the paper. The underlying sets use integer starts. The lemma `Ordinary.ball_pos` ensures that every start counted is positive.

### Shortcut time

1. [A060322](shortcut/A060322.lean) uses the unmodified upstream `Profile.Limit`. It proves the full-tree estimate, the shift to four, the normalized first-hit limit and a ratio error bound. The shift is the full-count version of Bobčík’s argument in “Removing returns to 1”.
2. [OddLayers](shortcut/OddLayers.lean) adapts the exponent-set argument and first difference from [PR 232803](https://github.com/lefttosolve2/open-math-agents/pull/232803). [A131450](shortcut/A131450.lean) proves `total_eq`, `difference`, `normalized` and `main`. [Target060322](shortcut/Target060322.lean) reuses `total_eq` to verify the catalogue's finite-set convention.
3. Section 7 of [First-hit counts in ordinary Collatz time](../papers/ordinary/ordinary.pdf) gives the written error estimate for the A131450 ratio. See [NOTICE.md](../NOTICE.md) for credits and the boundary between prior results and the applications.
