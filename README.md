# Prescribed-$r$ Square-Product Lower Bounds for Erdős Problem #930

> **Correction (21 December 2026).** The files first published on 20 December 2026 (tag `v0.1.0`) named the author as "Roland Toth". That name was introduced in error by the release tooling and does not belong to any contributor to this repository. The author, reviewer and copyright holder of record is Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr)), the owner of the publishing account and the submitter of record on erdosproblemaday.com. The corrected metadata is in this README, `CITATION.cff`, `NOTICE` and `palomar/formalization.yaml`; the tag and its commit are kept unchanged as history. The same edit states Skałba's theorems precisely and how the results here differ (see **Prior work**), and adds the **AI assistance & review** section that the 0.1.0 README lacked. No Lean file, statement, certificate, checker or verification script changed.

**Version 0.1.0.** The full fixed-$r$ conjecture of [Erdős Problem #930](https://www.erdosproblems.com/930) (tracked as `open` in `teorth/erdosproblems` and `FormalConjectures/ErdosProblems/930.lean`) remains **open**. This repository does not settle the open fixed-$r$ conjecture.

Instead, this repository separates two distinct contributions:

1. **Lean 4 kernel-verified prescribed-$r$ lower bounds (`Proof/`, 7 kernel-replayed modules, 40 audited theorems, standard axioms only, zero `sorry` / `admit` / `native_decide`):**
   - **General prime-counting construction (`Erdos930.grid`, `Erdos930.gridSquare`, `Erdos930.transfer`):** for any positive integers $r, d$ with $\pi(2rd) \le r$, there exist **exactly $r$** strictly ordered disjoint positive integer intervals inside $[1, 2rd]$, each of inclusive length $d$ or $2d$, whose combined product is a perfect square. Consequently, any valid length threshold $k$ for $r$ in Erdős #930 must satisfy $k > d$. All results under this heading are lower bounds on a threshold; whether a threshold exists for a given $r \ge 2$ is the open conjecture and is not shown here.
   - **Explicit elementary numeric threshold (`Erdos930.explicitBound`, `Erdos930.prescribed`, `Erdos930.prescribedLower`):** proving $q \sum_{i=1}^q \pi(2^i) \le 10 \cdot 2^q$ from Mathlib's `primorial_le_four_pow` yields $\pi(2rd) \le r$ — and hence an exact-$r$ square-product family forcing $k > d$ — whenever
     $$10 \cdot 2^{4d+1} \le (4d+1)r.$$
   - **Fourteen explicit small-count certificates (`Erdos930.three`, `Erdos930.case4`–`Erdos930.case16`, `Erdos930.smallCounts`):** pure-kernel (`decide +kernel`) verification of explicit square-product families of exactly $r$ disjoint intervals forcing:

     | Interval count $r$ | $3$ | $4$ | $5\text{--}7$ | $8\text{--}10$ | $11\text{--}16$ |
     |---:|---:|---:|---:|---:|---:|
     | Witness minimum length $d$ | $8$ | $9$ | $11$ | $12$ | $13$ |
     | Forced threshold bound | $k \ge 9$ | $k \ge 10$ | $k \ge 12$ | $k \ge 13$ | $k \ge 14$ |

   - **Literal upstream alignment (`Proof/Statement.lean`, `Erdos930.unpack`, `Erdos930.thresholds`):** `Proof/Statement.lean` extracts `IsPower` and the proposition of `Erdos930.erdos_930` verbatim from `FormalConjectures/ErdosProblems/930.lean` at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (verified literally against `930.lean.txt` by `check.py`). `Erdos930.thresholds` takes the open conjecture `Question` as an explicit hypothesis; the unconditional implications are `transfer`, `smallCounts`, and `prescribedLower`.

2. **Separate uncertified C++17 two-interval search outside Lean (`two.cpp`, `check_search.py`):**
   - An independent C++17 search (not entering any Lean proof) that checks two disjoint positive integer intervals of inclusive length at least $5$ for **square** products up to endpoint $N = 8{,}000{,}000$, finding **zero** square products in that range.
   - This finite experiment leaves **odd powers** ($l \ge 3$) and **larger endpoints** ($> 8{,}000{,}000$) completely open and is strictly separated from the Lean 4 formalization.

**Author:** Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr))  
**Upstream statement pin:** `FormalConjectures/ErdosProblems/930.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/930.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (included verbatim as `930.lean.txt`, SHA-256 `509d6f8a3732545f8e0576868dcdadc6182213974f62d6bea06f919edb352bb8`)  
**Prior work note (checked 20 December 2026; Skałba's theorems stated precisely on 21 December 2026):** Erdős and Selfridge (1975) resolved $r = 1$ with $k = 2$ (formalized in Lean 4 in `PALOMAR-2026-12-13-000008`). Skałba (2003) proved that blocks of three consecutive integers give square products for every prescribed block count $k \ge 2$ (which forces $k(r) \ge 4$ for every $r \ge 2$), and (2003, 2019) that for every block length and every exponent *some* number of disjoint equal-length blocks has a perfect-power product, the number of blocks being left unprescribed (exact statements and the comparison with the results here are in **Prior work** below); Ulas (2005), Bauer–Bennett (2007), Bennett–van Luijk (2012), and Yıldız–Gürel (2020) constructed infinite families and examples of square products of equal-length blocks ($l = 4, 5, 6, 7$); Wilder (2026) gave the two-block length-four square-product example forcing $k \ge 5$ for $r = 2$; Cassidy (2026) and Koch (2026) proved scale-sensitive prime-witness exclusions in the opposite direction (see **Prior work** below). No earlier public source proving these prescribed-$r$ lower bounds ($\pi(2rd) \le r \implies k > d$, explicit $10 \cdot 2^{4d+1} \le (4d+1)r$, and the 14 Lean-verified certificates forcing $k \ge 9 \dots 14$ for $r = 3 \dots 16$) was found on 20 December 2026 in the sources checked.

## The problem

[Erdős Problem #930](https://www.erdosproblems.com/930) asks:

> Is it true that, for every $r \ge 1$, there exists $k$ such that if $I_1, \dots, I_r$ are disjoint intervals of consecutive positive integers, all of length at least $k$, then
> $$\prod_{1 \le i \le r} \prod_{m \in I_i} m$$
> is never a perfect power ($m^l$ with $m, l \in \mathbb{N}$ and $l > 1$)?

In [`FormalConjectures/ErdosProblems/930.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/930.lean), the open statement is formalized as:

```lean
def IsPower (n : ℕ) : Prop :=
  ∃ m l, 1 < l ∧ m^l = n

@[category research open, question, AMS 11]
theorem erdos_930 :
    ∀ r > 0, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
      (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
        (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
          ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) := by
  sorry
```

In `Proof/Statement.lean`, `IsPower` and the proposition after `theorem erdos_930 :` (named `Question`) are reproduced verbatim, and `Excludes r k` names the inner predicate for fixed $r, k$, with definitional equivalence `unpack : Question ↔ ∀ r > 0, ∃ k, Excludes r k := Iff.rfl`. Note that $0$ and $1$ satisfy `IsPower` ($0 = 0^2$, $1 = 1^2$); `Erdos930.zeroLength` records the edge case `¬ Excludes r 0` via empty intervals $[1, 0]$, and `Erdos930.oneCell` records `SquareFamily 1 1` via $[1, 1]$.

## Mathematical proof (Lean 4 kernel-verified)

### 1. Parity selection over $\mathbb{F}_2^{\pi(2rd)}$ (`Proof/Parity.lean`)

Partition $[1, 2rd]$ into $2r$ consecutive cells $B_j = [jd + 1, (j + 1)d]$ ($0 \le j < 2r$) of inclusive length $d$. Assign each cell its vector of prime-exponent parities over the $\pi(2rd)$ primes $\le 2rd$.

Choose a maximum-size subset $S \subseteq \{0, \dots, 2r - 1\}$ with zero vector sum over $\mathbb{F}_2^{\pi(2rd)}$ (`paritySelection`, nonempty since $\emptyset$ has zero sum). If the complement $R = \{0, \dots, 2r - 1\} \setminus S$ had $|R| > \pi(2rd)$, then $2^{|R|} > 2^{\pi(2rd)}$ would force two distinct subsets $X, Y \subseteq R$ with the same parity sum; their symmetric difference $D = (X \setminus Y) \cup (Y \setminus X) \subseteq R$ would be nonempty, disjoint from $S$, and have zero sum, strictly enlarging $S$ — a contradiction. Hence $|R| \le \pi(2rd) \le r$, so $|S| \ge r$. Because every integer in $[1, 2rd]$ is positive and has all prime factors $\le 2rd$, every prime divides $\prod_{j \in S} \prod_{x \in B_j} x$ to an even exponent, so the product is a square (`manyCells`).

### 2. Greedy packing to exactly $r$ intervals (`Proof/Pack.lean`)

Given $S \subseteq \{0, \dots, 2r - 1\}$ with $|S| \ge r$, we pack the cells in $S$ into **exactly $r$** strictly ordered disjoint intervals of length $d$ or $2d$ without changing their product (`pack`):

- Partitioning $\{0, \dots, 2r - 1\}$ into $r$ adjacent pairs gives at least $|S| - r$ full pairs, and merging any $|S| - r$ full pairs leaves $(|S| - r) + (|S| - 2(|S| - r)) = r$ intervals.
- Equivalently, `Proof/Pack.lean` carries out a clean greedy induction on $r$ maintaining $S \subseteq [a, b)$ with $r \le |S|$ and ($b \le a + 2r$ or $|S| = r$): let $i = \min S$. If $|S| = r$, emit cells individually. If $|S| > r$ and $i + 1 \in S$, merge $[i, i + 1]$ into a single length-$2d$ interval (`twoCells`) and advance the lower bound to $i + 2$. If $|S| > r$ and $i + 1 \notin S$, emit $[i]$ of length $d$ and still advance the lower bound to $i + 2$ (since $i + 1 \notin S$).

Combining `manyCells` and `pack` yields `grid` and `gridSquare`: whenever $d > 0$ and $\pi(2rd) \le r$, there exist $r$ strictly ordered disjoint intervals in $[1, 2rd]$ of lengths $d$ or $2d$ whose product is a square.

### 3. Elementary explicit prime-counting bound (`Proof/Size.lean`)

Define $C(q) = \sum_{i=1}^q \pi(2^i)$ (`cost`). For any prime $p$ and any $i \ge 0$, doubling the cutoff from $2^i$ to $2^{i+1}$ doubles $\min(p, 2^i)$ unless $p \le 2^{i+1}$; charging an extra factor of $2$ for each prime $p \le 2^{i+1}$ and multiplying over all primes $p \le n$ gives (`dyadic`):
$$2^{q \pi(n)} \le 2^{C(q)} \prod_{p \le n} p \le 2^{C(q) + 2n},$$
using Mathlib's `primorial_le_four_pow` ($\prod_{p \le n} p \le 4^n$), hence $q \pi(n) \le C(q) + 2n$ (`primeBound`). Trivially $C(q) \le 2 \cdot 2^q$ (`costSimple`). Substituting $(q + 1, 2^{q+1})$ into `primeBound` gives $(q + 1)\pi(2^{q+1}) \le 4 \cdot 2^{q+1}$, and expanding
$$(q + 1)C(q + 1) = qC(q) + C(q) + (q + 1)\pi(2^{q+1}) \le 10 \cdot 2^q + 2 \cdot 2^q + 4 \cdot 2^{q+1} = 10 \cdot 2^{q+1}$$
proves $q C(q) \le 10 \cdot 2^q$ by induction (`costSharp`). Setting $q = 4d + 1$ in $10 \cdot 2^{4d+1} \le (4d + 1)r$ yields $C(4d + 1) \le r$ (`explicitBound`), and then $(4d + 1)\pi(2rd) \le C(4d + 1) + 4rd \le (4d + 1)r$, so $\pi(2rd) \le r$ (`manyPrimesBound`).

### 4. Small-count certificates and threshold transfer (`Proof/Transfer.lean`, `Proof/Examples.lean`, `Proof/Result.lean`)

Any `SquareFamily r d` witness satisfies the hypotheses of `Excludes r k` for every $k \le d$ (taking $m = z$ and $l = 2 > 1$), giving the unconditional implication `transfer : SquareFamily r d → ∀ k, Excludes r k → d < k`.

`Proof/Examples.lean` instantiates `certificate` on 14 explicit interval lists (`three`, `case4` through `case16`, mirrored in `certificates.json`), discharging interval-fit and exact square equality purely inside the Lean kernel (`by decide +kernel`):

| $r$ | Min length $d$ | Forced $k$ | Max endpoint | Theorem |
|---:|---:|---:|---:|---|
| 3 | 8 | $k \ge 9$ | 122 | `Erdos930.three` (`threeLower`) |
| 4 | 9 | $k \ge 10$ | 210 | `Erdos930.case4` |
| 5 | 11 | $k \ge 12$ | 222 | `Erdos930.case5` |
| 6 | 11 | $k \ge 12$ | 222 | `Erdos930.case6` |
| 7 | 11 | $k \ge 12$ | 222 | `Erdos930.case7` |
| 8 | 12 | $k \ge 13$ | 1081 | `Erdos930.case8` |
| 9 | 12 | $k \ge 13$ | 1081 | `Erdos930.case9` |
| 10 | 12 | $k \ge 13$ | 1081 | `Erdos930.case10` |
| 11 | 13 | $k \ge 14$ | 1276 | `Erdos930.case11` |
| 12 | 13 | $k \ge 14$ | 1275 | `Erdos930.case12` |
| 13 | 13 | $k \ge 14$ | 1275 | `Erdos930.case13` |
| 14 | 13 | $k \ge 14$ | 1275 | `Erdos930.case14` |
| 15 | 13 | $k \ge 14$ | 1275 | `Erdos930.case15` |
| 16 | 13 | $k \ge 14$ | 1275 | `Erdos930.case16` |

## Lean 4 module & theorem summary

All 7 modules (`Proof.Statement`, `Proof.Transfer`, `Proof.Examples`, `Proof.Pack`, `Proof.Parity`, `Proof.Size`, `Proof.Result`) are compiled under Lean `v4.34.1` / Mathlib `v4.34.1`, replayed by `leanchecker`, and audited out-of-band across all **40 theorems** (zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

| Key theorem | Module | Statement |
|---|---|---|
| `Erdos930.unpack` | `Proof.Statement` | `Question ↔ ∀ r > 0, ∃ k, Excludes r k` (`Iff.rfl`) |
| `Erdos930.transfer` | `Proof.Transfer` | `SquareFamily r d → ∀ k, Excludes r k → d < k` |
| `Erdos930.grid` | `Proof.Parity` | `0 < d → π(2rd) ≤ r → ∃ z, Packed r d 0 (2*r*d) (z^2)` |
| `Erdos930.gridSquare` | `Proof.Parity` | `0 < d → π(2rd) ≤ r → SquareFamily r d` |
| `Erdos930.explicitBound` | `Proof.Size` | `10 * 2^(4*d+1) ≤ (4*d+1)*r → π(2rd) ≤ r` |
| `Erdos930.prescribed` | `Proof.Result` | `0 < d → 10 * 2^(4*d+1) ≤ (4*d+1)*r → ∃ z, Packed r d 0 (2*r*d) (z^2)` |
| `Erdos930.prescribedLower` | `Proof.Result` | `0 < d → 10 * 2^(4*d+1) ≤ (4*d+1)*r → ∀ k, Excludes r k → d < k` |
| `Erdos930.smallCounts` | `Proof.Examples` | Conjunction of all 14 lower bounds for $r = 3 \dots 16$ |
| `Erdos930.thresholds` | `Proof.Result` | Conditional summary taking `h : Question` as explicit hypothesis |
| `Erdos930.zeroLength`, `Erdos930.oneCell` | `Proof.Result` | Edge-case anchors (`¬ Excludes r 0`, `SquareFamily 1 1`) |

## Independent Python cross-check (`check.py`)

`check.py` (Python 3.10+ standard library, run with `python3 -O check.py`) independently verifies:
- exact SHA-256 of `930.lean.txt` and literal extraction of `IsPower` and `Question` into `Proof/Statement.lean` (plus a negative control mutating `i < j` to `i ≤ j`),
- exact arbitrary-precision product and integer square root checks on all 14 certificates in `certificates.json` and their verbatim appearance in `Proof/Examples.lean`, plus 9 negative controls (order, overlap, zero endpoint, short interval, empty interval, lost interval, bad root, exponent $1$, extra factor) and positive controls for $(1,1)$, $(2,2)$, and $(2,4)$,
- an independent constructive GF(2) column-basis implementation of `grid(r, d)` tested on $(2,1)$, $(200,3)$, $(2000,4)$, and $(9000,5)$ (plus a negative control rejecting $(2,5)$).

## Separate uncertified C++ two-interval experiment (`two.cpp`, `check_search.py`)

This finite experiment is **completely separate from the Lean 4 proof** and checks **squares only**.

For two disjoint intervals $[a, b]$ and $[c, d]$ with $1 \le a \le b < c \le d \le N$ and inclusive lengths $\ge k$, `two.cpp` verifies directly that the largest prime $\le x$ exceeds $x/2$ for all $2 \le x \le N$ (Bertrand's postulate over $[2, N]$). Consequently, if the upper interval $[c, d]$ contained a prime, its largest prime would exceed $d/2$ and appear to valuation $1$ in the combined product, which cannot be a square. Thus only prime-free upper intervals $[c, d]$ need enumeration.

- **Both intervals prime-free:** indexed in a chained hash table on 64-bit XOR parity hashes, matching earlier prime-free intervals with $b < c$.
- **Lower interval containing a prime:** its largest prime $p \le b$ occurs once, and no element of $[a, b]$ has a larger prime factor, so $p$ must equal the largest prime factor of odd valuation in $\prod_{m=c}^d m$. For each prime-free $[c, d]$, `top[n]` records the largest prime factor of **odd valuation** (i.e., dividing the squarefree part of $n$). Taking $\max_{c \le n \le d} \mathrm{top}[n]$ suffices whenever that maximum exceeds $d - c$ (since such a prime divides at most one term of $[c, d]$); otherwise `two.cpp` recomputes exact odd-valuation primes over $[c, d]$. It then scans $b$ from $p$ to just before the next prime (with $b < c$) and looks up matching prefixes $a - 1 < p$ via a chained prefix hash table.
- **Exact final check:** every hash collision is retained and checked by exact prime factorization of all integers in $[a, b]$ and $[c, d]$.

`check_search.py` compiles `two.cpp` (`g++ -O3 -std=c++17`) and cross-checks it against an independent Python brute-force solver for $N = 52$, $k \in \{2, 3, 4, 5\}$ under both normal hashes and all-zero hashes (forcing full collisions), plus checks recovery of the length-four control $(33, 36, 1680, 1683)$ for $N = 2000, k = 4$.

To repeat the optional full search through endpoint $N = 8{,}000{,}000$ at $k = 5$ (not run by default in `verify.sh`):

```bash
python3 -B -O check_search.py --full
```

This finds zero square products of two disjoint intervals of minimum length $5$ with right endpoint $\le 8{,}000{,}000$. It leaves odd powers ($l \ge 3$) and right endpoints $> 8{,}000{,}000$ open.

## Verification

To run the Python certificate/statement/GF(2) cross-checks, the small C++ search cross-check, compile all 7 Lean modules, kernel-replay all 7 modules in `leanchecker`, and audit the transitive axioms of all 40 exported theorems:

```bash
bash verify.sh
```

`verify.sh` runs `python3 -O check.py`, `python3 -B -O check_search.py`, fetches the matching Mathlib build cache if `.lake/packages/mathlib/.lake/build` is absent, and executes `scripts/lean_gate.py` (source scan, `lake build`, `lake-manifest.json` pin verification, `leanchecker` kernel replay of all 7 `Proof.*` modules, and out-of-band `scripts/lean/GateAudit.lean` axiom audit). GitHub Actions runs `bash verify.sh` on every push to `main`, release tag `v*`, and pull request (`.github/workflows/verify.yml`).

## Prior work

Checked on **20 December 2026** across `teorth/erdosproblems`, `erdosproblemaday.com/problem/930`, `google-deepmind/formal-conjectures`, the Palomar Registry, GitHub, arXiv, Zenodo, and web search. Prior works are cited neutrally without judging correctness:

- **Single interval ($r = 1$):** P. Erdős and J. L. Selfridge, *The product of consecutive integers is never a power*, Illinois J. Math. 19 (1975), 292–301, proving $k = 2$ suffices for $r = 1$. Formalized in Lean 4 in [`PALOMAR-2026-12-13-000008`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008) (linked to the two solved $r = 1$ variants in `FormalConjectures/ErdosProblems/930.lean`).
- **Database & formal statement:** Tracked as `open` in [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems) and [`erdosproblemaday.com/problem/930`](https://erdosproblemaday.com/problem/930) (whose July 2026 automated run was `SKIPPED`); formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/930.lean).
- **Power products of disjoint blocks (Skałba, 2003 and 2019).** Write $f(x) = (x + 1)(x + 2) \cdots (x + l)$ for the product of a block of $l$ consecutive integers.
  - M. Skałba, *Products of disjoint blocks of consecutive integers which are powers*, Colloq. Math. 98 (2003), no. 1, 1–3 ([DOI 10.4064/cm98-1-1](https://doi.org/10.4064/cm98-1-1)). **Theorem 1:** for blocks of three consecutive integers ($f(x) = x^3 - x$) and squares, every fixed $k \ge 2$ admits infinitely many solutions of $\prod_{i=1}^{k} f(x_i) = y^2$ with $2 \le x_1 < \dots < x_k$ and $x_{j+1} \ge x_j + 3$. In the terms of Erdős #930 this forces $k(r) \ge 4$ for every $r \ge 2$. **Theorem 2:** for every $l \ge 2$ and every prime $q$ there are nonnegative integers $x_1, \dots, x_k, y$, with the number of blocks $k$ *not* prescribed, such that $\prod_{i=1}^{k} f(x_i) = y^q$, $x_1 < \dots < x_k$, $x_{j+1} \ge x_j + l$ and $x_k + l < e^{cql}$, where $c = 30 \log 113 / 113 < 1.25506$; moreover the number $N(x)$ of such solutions with $x_k + l \le x$ satisfies $N(x) \gg 2^{x / (l(1 + o(1)))}$. The proof applies the Davenport constant of $C_q^{\pi(x)}$ and a theorem of Olson to the $\lfloor x / l \rfloor$ consecutive blocks of length $l$ that partition $[1, x]$, selecting a sub-collection whose product is a $q$-th power.
  - M. Skałba, *Products of disjoint blocks of integers being high powers*, Int. J. Number Theory 15 (2019), no. 1, 85–88 ([DOI 10.1142/S1793042118501749](https://doi.org/10.1142/S1793042118501749)): for given $l \ge 2$ and $\varepsilon > 0$ there is a constant $C(\varepsilon)$ such that for *any* exponent $q$ such a solution exists with $x_k + l < C(\varepsilon)\, q^{d(l) + \varepsilon}$, where $d(l) = e^{1/l} / (e^{1/l} - 1)$.
  - **How the results here differ.** The parity selection in `Proof/Parity.lean` is an argument of Skałba's type: a zero-sum sub-collection of consecutive cells, for $q = 2$. What is added here is a count and an explicit condition. A *maximum* zero-sum selection $S$ among the $2r$ cells of length $d$ that partition $[1, 2rd]$ leaves at most $\pi(2rd)$ cells unused, so $\pi(2rd) \le r$ leaves at least $r$ selected cells, and `Proof/Pack.lean` merges adjacent selected cells into *exactly $r$* intervals of length $d$ or $2d$. Skałba's Theorem 2 and his 2019 result fix the block length and bound where a solution lies, but leave the number of blocks free, so they give no statement at a prescribed $r$; the condition $10 \cdot 2^{4d+1} \le (4d + 1)r$ proved here relates $d$ to $r$ explicitly. Skałba's results are more general in respects not treated here: exponents other than $2$, one fixed block length, and infinitely many solutions at a fixed block count for length $3$.
- **Equal-length square families (Erdős–Graham / Erdős #363):** M. Ulas (2005), M. Bauer and M. A. Bennett (2007), M. A. Bennett and R. van Luijk (2012), and B. Yıldız (2016) / B. Yıldız and E. Gürel, *On a Problem of Erdős and Graham*, Bull. Braz. Math. Soc. 51 (2020), 397–415, construct infinite families and explicit examples of square products of disjoint blocks of equal lengths $4, 5, 6, 7$.
- **Two-block length-four control ($r = 2, k \ge 5$):** `jaredwilder/erdos930-consecutive-block-square` (Sep 2026) documents the two-block length-four square-product example $\{33, 34, 35, 36\} \cup \{1680, 1681, 1682, 1683\}$ ($3{,}361{,}826{,}160^2$, used here as a positive control in `check.py` and `check_search.py`), along with small-box checks, Pell families for lengths $2\text{--}3$, and length-2 cube examples.
- **Scale-sensitive exclusion regions (Dec 2026):** `eliottcassidy2000/math` (`erdos930_deterministic_interior_block_prime_witness_erdos_20261211.md`) and B. L. Koch, *Primes of valuation one in products over disjoint intervals*, Zenodo [`25161432`](https://zenodo.org/records/25161432) (13 Dec 2026), prove scale-sensitive upper bounds / prime-witness exclusions in the opposite direction while leaving the unrestricted fixed-$r$ conjecture open.

None of the sources checked on 20 December 2026 proves the prescribed-$r$ exact-count square-product lower bounds ($\pi(2rd) \le r \implies k > d$, explicit $10 \cdot 2^{4d+1} \le (4d+1)r$) or formalizes the 14 small-count certificates forcing $k \ge 9, 10, 12, 13, 14$ for $r = 3 \dots 16$ in Lean 4. Skałba's Theorem 1 (2003) is an earlier prescribed-count lower bound, $k(r) \ge 4$ for every $r \ge 2$; the explicit certificates here are stronger for $r = 3, \dots, 16$.

## AI assistance & review

Proof discovery, Lean 4 formalization, and the separate C++17 search were developed with Codex (`gpt-6.3-astra`), followed by independent blind mathematical review (no objection found), independent blind Lean statement fidelity audit (pass, zero fatal errors or gaps), independent Python certificate, statement-pin and GF(2) cross-checks (`check.py`, `check_search.py`), `leanchecker` kernel replay of all 7 modules, and an out-of-band axiom audit across all 40 exported theorems. Reviewed and authorized for publication by Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr)). The 21 December 2026 correction at the top of this README (metadata, the Skałba comparison and this section) was drafted by a GLM 5.4 session from the release report and the sources cited above; it changed no proof.

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
