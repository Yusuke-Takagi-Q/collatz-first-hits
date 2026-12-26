# The ordinary probability law

This index is for the ordinary build only. Paths are relative to the generated Ord/ directory. Read the formulas with Appendix B of [the paper](../../papers/ordinary/ordinary.tex). The application of [ordinary.patch](ordinary.patch) precedes import redirection, which preserves line numbers. [The manifest](sources.json) records source paths and SHA-256 digests.

The new [OrdinaryBase.lean](OrdinaryBase.lean) defines the trial. [OrdinaryBias.lean](OrdinaryBias.lean) applies the modified pruning estimate to a fixed count. The shortcut and ordinary builds must use separate module search paths.

## Exact statements

The first two declarations are in Collatz.Marked in the modified Marked/Uniform.lean. The last is in Ordinary in OrdinaryBias.lean.

~~~lean
theorem signed {d k : ℕ} (hd : Settings d k) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
      (∀ w, |z w| ≤ 1) →
      (∀ a b, visible d ((h+1)*d) a b → z a = z b) →
      |trial ((h+1)*d) (fun w => z w * flag d j h x w)| ≤ K * decay d c (j,h)

theorem block_settings : Settings (2^60) 48

theorem comparison :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n j : ℕ) (x : ℤ),
      |((Real.sqrt 21 - 3)/2)^(n+j) *
        ((tally (fun y => 3 ∣ y) n j x:ℝ) - (tally (fun _ => True) n j x:ℝ)/3)| ≤
          K * Real.exp (-c * (Real.log (2+n))^2)
~~~

## Changed files

Ranges below use unified diff notation (start,count). The final column links to the complete hunk. A zero count marks a deletion or insertion.

### BridgeAverages

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeAverages.lean)

Use positive linearity, $|\mathcal{T} f|\le\mathcal{T}|f|$, and the coverage tail.

| Upstream | Modified | Patch |
|---|---|---|
| 1,4 | 1,4 | [L3](ordinary.patch#L3) |
| 8,60 | 8,60 | [L9](ordinary.patch#L9) |
| 80,7 | 80,7 | [L94](ordinary.patch#L94) |
| 102,11 | 102,11 | [L103](ordinary.patch#L103) |
| 119,12 | 119,12 | [L118](ordinary.patch#L118) |
| 137,9 | 137,9 | [L133](ordinary.patch#L133) |
| 153,7 | 153,7 | [L145](ordinary.patch#L145) |

### BridgeClose

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeClose.lean)

Charge a selected list at most $2K_H e^{-3c_0 S/4}$ under $\mathcal{T}$.

| Upstream | Modified | Patch |
|---|---|---|
| 19,16 | 19,7 | [L156](ordinary.patch#L156) |
| 44,7 | 35,7 | [L174](ordinary.patch#L174) |
| 53,7 | 44,7 | [L183](ordinary.patch#L183) |
| 76,7 | 67,7 | [L192](ordinary.patch#L192) |
| 89,7 | 80,7 | [L201](ordinary.patch#L201) |
| 103,9 | 94,9 | [L210](ordinary.patch#L210) |
| 118,7 | 109,7 | [L222](ordinary.patch#L222) |
| 130,7 | 121,7 | [L231](ordinary.patch#L231) |
| 147,8 | 138,8 | [L240](ordinary.patch#L240) |

### BridgeEnd

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeEnd.lean)

The complementary bin charge is at most $2e^{-m}$ under $\mathcal{T}$.

| Upstream | Modified | Patch |
|---|---|---|
| 11,7 | 11,7 | [L253](ordinary.patch#L253) |
| 31,7 | 31,7 | [L262](ordinary.patch#L262) |
| 63,34 | 63,6 | [L271](ordinary.patch#L271) |
| 100,7 | 72,7 | [L306](ordinary.patch#L306) |
| 124,8 | 96,8 | [L315](ordinary.patch#L315) |

### BridgeMain

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeMain.lean)

Use the new trial in the analytic hypotheses. Drop the old shortcut conclusions.

| Upstream | Modified | Patch |
|---|---|---|
| 40,42 | 40,8 | [L328](ordinary.patch#L328) |

### BridgeProbability

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/BridgeProbability.lean)

The mean-one tilt is $\mathcal D_{s,r}$, with disjoint windows independent.

| Upstream | Modified | Patch |
|---|---|---|
| 11,43 | 11,48 | [L374](ordinary.patch#L374) |
| 56,10 | 61,11 | [L440](ordinary.patch#L440) |
| 93,20 | 99,20 | [L454](ordinary.patch#L454) |
| 115,8 | 121,8 | [L483](ordinary.patch#L483) |
| 124,7 | 130,7 | [L494](ordinary.patch#L494) |
| 133,12 | 139,12 | [L503](ordinary.patch#L503) |

### Clipped

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/Clipped.lean)

Average clipped prefix tests with $\mathcal{T}$. Prefix and suffix expectations factor.

| Upstream | Modified | Patch |
|---|---|---|
| 63,29 | 63,29 | [L520](ordinary.patch#L520) |
| 95,11 | 95,11 | [L559](ordinary.patch#L559) |
| 111,10 | 111,10 | [L573](ordinary.patch#L573) |

### FreePrice

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/FreePrice.lean)

Sum over words with weight $u_{s,r}$. Drop the shortcut-only price bound.

| Upstream | Modified | Patch |
|---|---|---|
| 9,12 | 9,12 | [L588](ordinary.patch#L588) |
| 23,7 | 23,7 | [L605](ordinary.patch#L605) |
| 31,7 | 31,7 | [L614](ordinary.patch#L614) |
| 40,7 | 40,7 | [L623](ordinary.patch#L623) |
| 107,23 | 107,4 | [L632](ordinary.patch#L632) |

### GapSelector

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/GapSelector.lean)

The discount $e^{-\lambda C_H}$ leaves bin cost at most $e^{-m}$.

| Upstream | Modified | Patch |
|---|---|---|
| 37,9 | 37,9 | [L658](ordinary.patch#L658) |
| 49,7 | 49,7 | [L671](ordinary.patch#L671) |
| 59,12 | 59,12 | [L680](ordinary.patch#L680) |
| 126,7 | 126,7 | [L697](ordinary.patch#L697) |

### HighCode

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/HighCode.lean)

Reweighting by $(3/q)^r$ gives each code mass $q^s$.

| Upstream | Modified | Patch |
|---|---|---|
| 112,22 | 112,22 | [L708](ordinary.patch#L708) |

### HighLift

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/HighLift.lean)

At full precision multiply fibre size by $q^{s+r}$. At lower precision use the largest lift.

| Upstream | Modified | Patch |
|---|---|---|
| 31,19 | 31,19 | [L745](ordinary.patch#L745) |
| 97,7 | 97,7 | [L772](ordinary.patch#L772) |
| 106,9 | 106,9 | [L781](ordinary.patch#L781) |
| 116,8 | 116,8 | [L794](ordinary.patch#L794) |

### HighSections

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/HighSections.lean)

Use $q^{s+r}\le(3/4)^s$ on high counts and the old tail to obtain $e^{-c_0s}$.

| Upstream | Modified | Patch |
|---|---|---|
| 12,11 | 12,11 | [L807](ordinary.patch#L807) |
| 26,22 | 26,34 | [L823](ordinary.patch#L823) |

### IntervalCost

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/IntervalCost.lean)

Compose conditional $\mathcal{T}$ bounds. The two endpoint densities cost a factor two.

| Upstream | Modified | Patch |
|---|---|---|
| 57,28 | 57,28 | [L867](ordinary.patch#L867) |
| 87,18 | 87,18 | [L904](ordinary.patch#L904) |
| 123,15 | 123,15 | [L928](ordinary.patch#L928) |

### IntervalMain

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/IntervalMain.lean)

For $i$ intervals the bound is $2K_H^{i+1}e^{-c_0S}$. Drop the shortcut corollaries.

| Upstream | Modified | Patch |
|---|---|---|
| 75,13 | 75,13 | [L950](ordinary.patch#L950) |
| 130,18 | 130,4 | [L966](ordinary.patch#L966) |

### LayoutGrid

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/LayoutGrid.lean)

Refine the grid under $\mathcal{T}$, preserving total probability.

| Upstream | Modified | Patch |
|---|---|---|
| 42,7 | 42,7 | [L987](ordinary.patch#L987) |

### LayoutMass

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/LayoutMass.lean)

A row weighs $\pi_{s,r}$. The mass of disjoint rows is their product.

| Upstream | Modified | Patch |
|---|---|---|
| 17,48 | 17,48 | [L998](ordinary.patch#L998) |
| 73,7 | 73,7 | [L1060](ordinary.patch#L1060) |

### Marked/Estimates

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Marked/Estimates.lean)

Use $\mathcal{T}$ for the bin estimate and both parts of the scale argument.

| Upstream | Modified | Patch |
|---|---|---|
| 22,8 | 22,8 | [L1071](ordinary.patch#L1071) |
| 105,7 | 105,7 | [L1082](ordinary.patch#L1082) |
| 140,7 | 140,7 | [L1091](ordinary.patch#L1091) |
| 154,10 | 154,10 | [L1100](ordinary.patch#L1100) |
| 178,8 | 178,8 | [L1113](ordinary.patch#L1113) |

### Marked/Statement

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Marked/Statement.lean)

Take the expectation of the stopped increment under $\mathcal{T}$.

| Upstream | Modified | Patch |
|---|---|---|
| 2,8 | 2,8 | [L1126](ordinary.patch#L1126) |
| 91,7 | 91,7 | [L1137](ordinary.patch#L1137) |

### Marked/Uniform

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Marked/Uniform.lean)

The signed bound under $\mathcal{T}$ is $K e^{-cR}$. See Appendix A.

| Upstream | Modified | Patch |
|---|---|---|
| 37,7 | 37,7 | [L1148](ordinary.patch#L1148) |
| 90,7 | 90,7 | [L1157](ordinary.patch#L1157) |

### Marked

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Marked.lean)

Each history mass is $\mathcal{T}_t[\mathbf1_{\rm history}I]$. Sum with the signs of these masses.

| Upstream | Modified | Patch |
|---|---|---|
| 28,7 | 28,7 | [L1168](ordinary.patch#L1168) |
| 43,9 | 43,9 | [L1177](ordinary.patch#L1177) |
| 53,8 | 53,8 | [L1189](ordinary.patch#L1189) |

### OneInput

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/OneInput.lean)

Keep the segment inputs from the modified visible bound. Drop the two shortcut conclusions.

| Upstream | Modified | Patch |
|---|---|---|
| 15,24 | 15,4 | [L1202](ordinary.patch#L1202) |

### Profile/Block

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Profile/Block.lean)

Telescope the $\mathcal{T}$ increments at a cost of at most $t$ terms.

| Upstream | Modified | Patch |
|---|---|---|
| 5,7 | 5,7 | [L1229](ordinary.patch#L1229) |
| 75,34 | 75,34 | [L1238](ordinary.patch#L1238) |
| 158,12 | 158,12 | [L1285](ordinary.patch#L1285) |

### Profile/Probe

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Profile/Probe.lean)

Subtract the independent $\mathcal{T}_b$ mean of the suffix test from the legal-path sum.

| Upstream | Modified | Patch |
|---|---|---|
| 88,13 | 88,13 | [L1304](ordinary.patch#L1304) |
| 102,7 | 102,7 | [L1320](ordinary.patch#L1320) |
| 145,7 | 145,7 | [L1329](ordinary.patch#L1329) |

### Profile/Step

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Profile/Step.lean)

A prefix of length $r$ costs at most $2^r$. Keep pruning, omit the last shortcut tick.

| Upstream | Modified | Patch |
|---|---|---|
| 1,4 | 1,4 | [L1340](ordinary.patch#L1340) |
| 7,11 | 7,7 | [L1346](ordinary.patch#L1346) |
| 26,18 | 22,6 | [L1359](ordinary.patch#L1359) |
| 60,11 | 44,20 | [L1378](ordinary.patch#L1378) |
| 103,48 | 96,4 | [L1404](ordinary.patch#L1404) |

### Profile/Suffix

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Profile/Suffix.lean)

Use the recursion with $q,p$. One success has probability $bpq^{b-1}$. Omit the all-success test.

| Upstream | Modified | Patch |
|---|---|---|
| 22,7 | 22,7 | [L1455](ordinary.patch#L1455) |
| 36,12 | 36,12 | [L1464](ordinary.patch#L1464) |
| 49,21 | 49,22 | [L1480](ordinary.patch#L1480) |
| 71,7 | 72,7 | [L1507](ordinary.patch#L1507) |
| 84,11 | 85,11 | [L1516](ordinary.patch#L1516) |
| 118,79 | 119,4 | [L1530](ordinary.patch#L1530) |

### Profile/Tree

[Upstream source](https://github.com/bbobcik/math/blob/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked/Profile/Tree.lean)

Legal branches weigh $q,q^2$. Omit the old pruned shortcut recurrence and mass bounds.

| Upstream | Modified | Patch |
|---|---|---|
| 1,5 | 1,4 | [L1612](ordinary.patch#L1612) |
| 12,7 | 11,7 | [L1618](ordinary.patch#L1618) |
| 20,8 | 19,8 | [L1627](ordinary.patch#L1627) |
| 29,7 | 28,7 | [L1638](ordinary.patch#L1638) |
| 90,22 | 89,22 | [L1647](ordinary.patch#L1647) |
| 113,74 | 112,12 | [L1674](ordinary.patch#L1674) |

### RawActual

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawActual.lean)

Each word has weight $u_{s,r}$. Use character orthogonality before taking moduli.

| Upstream | Modified | Patch |
|---|---|---|
| 36,11 | 36,11 | [L1753](ordinary.patch#L1753) |
| 48,7 | 48,7 | [L1767](ordinary.patch#L1767) |

### RawAverage

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawAverage.lean)

The transform for rows of total length $s$ is $Y(z)^s$.

| Upstream | Modified | Patch |
|---|---|---|
| 23,9 | 23,9 | [L1778](ordinary.patch#L1778) |
| 33,7 | 33,7 | [L1790](ordinary.patch#L1790) |
| 67,18 | 67,18 | [L1799](ordinary.patch#L1799) |

### RawCharge

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawCharge.lean)

Use $A$ above. The collision price is at most $\pi(\mathbf c)+\exp(b\log 2+H-\kappa s)$.

| Upstream | Modified | Patch |
|---|---|---|
| 30,35 | 30,52 | [L1825](ordinary.patch#L1825) |
| 80,7 | 97,7 | [L1891](ordinary.patch#L1891) |

### RawChernoff

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawChernoff.lean)

The two tails cost $2(49/50)^s$, or $3(49/50)^s$ including extra candidates for $s\ge8b$.

| Upstream | Modified | Patch |
|---|---|---|
| 12,10 | 12,10 | [L1902](ordinary.patch#L1902) |
| 29,14 | 29,14 | [L1916](ordinary.patch#L1916) |
| 51,15 | 51,17 | [L1934](ordinary.patch#L1934) |
| 67,21 | 69,21 | [L1956](ordinary.patch#L1956) |

### RawClock

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawClock.lean)

If $2^{64i}\le s\le8r$, then $2^{32i}\pi_{s,r}\le2$.

| Upstream | Modified | Patch |
|---|---|---|
| 17,20 | 17,12 | [L1985](ordinary.patch#L1985) |

### RawCounts

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawCounts.lean)

Rows are nonnegative, positive on $0\le r\le s$, and sum to one.

| Upstream | Modified | Patch |
|---|---|---|
| 79,11 | 79,12 | [L2010](ordinary.patch#L2010) |
| 100,8 | 101,8 | [L2024](ordinary.patch#L2024) |

### RawEnds

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawEnds.lean)

For $s=nb,\ n\ge1$, use $(49/50)^se^{s/128}\le2^{-n}/256$.

| Upstream | Modified | Patch |
|---|---|---|
| 17,7 | 17,7 | [L2037](ordinary.patch#L2037) |
| 61,7 | 61,7 | [L2046](ordinary.patch#L2046) |

### RawFactor

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawFactor.lean)

The conditional character modulus $D$ is unchanged. Sum the cell with weight $u_{s,r}$.

| Upstream | Modified | Patch |
|---|---|---|
| 78,7 | 78,7 | [L2057](ordinary.patch#L2057) |

### RawInteger

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawInteger.lean)

Recover cardinalities by dividing cell mass by the positive $u_{s,r}$.

| Upstream | Modified | Patch |
|---|---|---|
| 73,14 | 73,14 | [L2068](ordinary.patch#L2068) |

### RawPeak

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawPeak.lean)

Thinning and the polynomial above give $s\pi_{s,r}^2\le4$ for $s\le8r$.

| Upstream | Modified | Patch |
|---|---|---|
| 1,24 | 1,25 | [L2087](ordinary.patch#L2087) |
| 45,7 | 46,7 | [L2119](ordinary.patch#L2119) |
| 56,10 | 57,12 | [L2128](ordinary.patch#L2128) |
| 68,4 | 71,98 | [L2145](ordinary.patch#L2145) |

### RawPure

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawPure.lean)

For $0\le z\le3$ the two constant rows weigh at most $2q^b$ after tilting.

| Upstream | Modified | Patch |
|---|---|---|
| 20,13 | 20,14 | [L2246](ordinary.patch#L2246) |
| 57,8 | 58,10 | [L2265](ordinary.patch#L2265) |
| 66,10 | 69,10 | [L2278](ordinary.patch#L2278) |

### RawPureBound

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawPureBound.lean)

For $n\ge1$ the combined constant-row cost is at most $4nq^b$.

| Upstream | Modified | Patch |
|---|---|---|
| 11,15 | 11,16 | [L2293](ordinary.patch#L2293) |
| 28,17 | 29,16 | [L2315](ordinary.patch#L2315) |
| 48,7 | 48,8 | [L2338](ordinary.patch#L2338) |
| 56,8 | 57,8 | [L2348](ordinary.patch#L2348) |

### RawRuns

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawRuns.lean)

The extra cost is $2^b\theta_0^s$, where $\theta_0\le3/4$.

| Upstream | Modified | Patch |
|---|---|---|
| 8,6 | 8,10 | [L2361](ordinary.patch#L2361) |
| 23,16 | 27,15 | [L2372](ordinary.patch#L2372) |
| 60,7 | 63,7 | [L2392](ordinary.patch#L2392) |

### RawShort

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawShort.lean)

Use $4T^2 q^b e^{b/16}\le1/16$ in the short range specified by $\mathrm{Tiny}(b,T)$.

| Upstream | Modified | Patch |
|---|---|---|
| 31,6 | 31,7 | [L2403](ordinary.patch#L2403) |
| 51,6 | 52,7 | [L2411](ordinary.patch#L2411) |
| 61,8 | 63,8 | [L2419](ordinary.patch#L2419) |

### RawTick

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawTick.lean)

On eligible bands $2^i\pi_{s,r}\le2/2^{31i}$ by the clock estimate.

| Upstream | Modified | Patch |
|---|---|---|
| 44,7 | 44,7 | [L2432](ordinary.patch#L2432) |
| 54,7 | 54,7 | [L2441](ordinary.patch#L2441) |

### RawView

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/RawView.lean)

The expectation of a history test is the sum of its values times $\pi(\mathbf c)$.

| Upstream | Modified | Patch |
|---|---|---|
| 52,7 | 52,7 | [L2452](ordinary.patch#L2452) |

### ResetGap

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/ResetGap.lean)

Gap estimates use $\mathcal{T}$ and the common penalty $e^{-\lambda C_H}$.

| Upstream | Modified | Patch |
|---|---|---|
| 95,7 | 95,7 | [L2463](ordinary.patch#L2463) |
| 106,7 | 106,7 | [L2472](ordinary.patch#L2472) |

### SignedCells

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/SignedCells.lean)

The mass is $\mathcal{T}[\mathbf1_{\rm cell}f]$. Sum over disjoint cells.

| Upstream | Modified | Patch |
|---|---|---|
| 45,31 | 45,31 | [L2483](ordinary.patch#L2483) |
| 80,8 | 80,8 | [L2524](ordinary.patch#L2524) |
| 92,7 | 92,7 | [L2535](ordinary.patch#L2535) |

### SignedDual

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/SignedDual.lean)

The absolute cell sum equals the supremum over bounded cell tests under $\mathcal{T}$.

| Upstream | Modified | Patch |
|---|---|---|
| 56,24 | 56,24 | [L2547](ordinary.patch#L2547) |
| 81,8 | 81,8 | [L2578](ordinary.patch#L2578) |

### SignedTransfer

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/SignedTransfer.lean)

Apply that duality to the signed bound for visible count tests under $\mathcal{T}$.

| Upstream | Modified | Patch |
|---|---|---|
| 40,7 | 40,7 | [L2591](ordinary.patch#L2591) |

### VisibleBound

[Upstream source](https://github.com/singletaps/collatz-inverse-tree-growth/blob/abebb367e66a9bc160b644778bf053689e194212/cprime/VisibleBound.lean)

Use the summable form of the signed bin estimate under $\mathcal{T}$.

| Upstream | Modified | Patch |
|---|---|---|
| 19,8 | 19,8 | [L2602](ordinary.patch#L2602) |

## Unpatched modules

These 80 files have no diff hunk. The driver redirects local imports in the generated tree. Some unpatched theorems inherit the new law through imported definitions.

- `BridgeDecay.lean`
- `GroupAssembly.lean`
- `GroupCharge.lean`
- `GroupChunks.lean`
- `GroupPick.lean`
- `GroupReady.lean`
- `GroupRecovery.lean`
- `GroupRows.lean`
- `GroupWidth.lean`
- `Joined.lean`
- `Profile/Rate.lean`
- `RawBinSum.lean`
- `RawBins.lean`
- `RawBlend.lean`
- `RawBound.lean`
- `RawBranches.lean`
- `RawCentres.lean`
- `RawChoose.lean`
- `RawCompose.lean`
- `RawDescribe.lean`
- `RawDom.lean`
- `RawExtract.lean`
- `RawFamily.lean`
- `RawFees.lean`
- `RawLength.lean`
- `RawLit.lean`
- `RawLock.lean`
- `RawLong.lean`
- `RawMarked.lean`
- `RawMask.lean`
- `RawParse.lean`
- `RawPath.lean`
- `RawPhaseGap.lean`
- `RawPlancherel.lean`
- `RawPotential.lean`
- `RawPrecision.lean`
- `RawPrice.lean`
- `RawRecover.lean`
- `RawSavings.lean`
- `RawScarce.lean`
- `RawSettings.lean`
- `RawSpectrum.lean`
- `RawStrips.lean`
- `RawTickets.lean`
- `RawTiles.lean`
- `RawTokens.lean`
- `RawTrack.lean`
- `RawVisible.lean`
- `RawWave.lean`
- `RawWords.lean`
- `ResetVisible.lean`
- `ScanAnchor.lean`
- `ScanAnnulus.lean`
- `ScanAnnulusCut.lean`
- `ScanBoard.lean`
- `ScanCover.lean`
- `ScanCross.lean`
- `ScanDistance.lean`
- `ScanFlow.lean`
- `ScanGain.lean`
- `ScanGeometry.lean`
- `ScanGrammar.lean`
- `ScanGrid.lean`
- `ScanHeads.lean`
- `ScanHoles.lean`
- `ScanList.lean`
- `ScanOption.lean`
- `ScanPair.lean`
- `ScanPlan.lean`
- `ScanPositive.lean`
- `ScanPulse.lean`
- `ScanPulseSum.lean`
- `ScanRoute.lean`
- `ScanRules.lean`
- `ScanSeeds.lean`
- `ScanStamp.lean`
- `ScanStubs.lean`
- `ScanTable.lean`
- `ScanWindows.lean`
- `SignedPhase.lean`

Coverage is 138 hunks in 46 modified files, 126 manifest entries in all.
