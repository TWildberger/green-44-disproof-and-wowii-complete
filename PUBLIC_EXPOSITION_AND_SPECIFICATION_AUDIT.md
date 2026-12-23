# Public Exposition & Specification Audit — Supercritical Disproof of Ben Green's Open Problem 44 and Final 11-Theorem Completion of Written on the Wall II

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`

---

## 1. Exact Theorem Statements & Mathematical Overview

### 1.1 Supercritical 5-Band Moiré Disproof of Open `Green44.green_44` (`Green44.green_44_disproved`)

- **Exact Lean Conclusion (`Solution.lean`):**
  ```lean
  theorem green_44_disproved :
      ¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
        let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
        (∀ i, (p i).Prime) →
        StrictMono p →
        (p 999) ^ 10 < N ^ 9 →
        (∀ i, (A i).card = (p i) / 2) →
        10 * remaining.card ≤ N)
  ```
- **Mathematical Structure (counterexample novelty unknown):**
  In *100 Open Problems* (Problem 44), Ben Green asks whether removing $\lfloor p_i / 2 \rfloor$ residue classes modulo $1{,}000$ distinct primes $p_0 < p_1 < \dots < p_{999} < N^{9/10}$ from $[1, N]$ always leaves at most $N / 10$ unsieved integers. While the answer is affirmative when $p_{999} < N^{1/2}$ (`green_44.variants.less_than_sqrt`, by the Large Sieve), the $N^{9/10}$ hypothesis allows all $1{,}000$ primes to cluster inside a narrow dyadic window $[p_0, p_{999}]$ of width $\Delta = p_{999} - p_0 = O(\log N)$ near $N^{9/10}$.
  - **Single-Band vs. Supercritical Multi-Band Regimes:** Computational sweep identifies the minimum single-band counterexample at $N = 81{,}541$ ($p_0 = 16{,}319, p_{999} = 26{,}317$, $8{,}159$ survivors in $[1, 8159]$). To establish that the failure persists well past the threshold $5^{10} = 9{,}765{,}625$ where $N^{9/10} < N / 5$ (so no single pre-modulus interval $[1, \lfloor p_0 / 2 \rfloor]$ can exceed $N / 10$), `Green44DisproofProofs.lean` formalizes a **supercritical 5-band Moiré construction** at $N = 12{,}000{,}000$:
    - Let $p_0 = 2{,}336{,}189 < \dots < p_{999} = 2{,}351{,}047$ be the $1{,}000$ primes immediately below $N^{9/10} \approx 2{,}351{,}048.46$, satisfying $p_{999}^{10} < N^9$ (certified in $O(1)$ kernel steps via exact positive additive slack $(2351047^{10} + 1) + d = 12000000^9$).
    - Primality of all $1{,}000$ primes is certified with `0` `native_decide` via a balanced depth-$8$ binary tree (`wheelTree`) checking $6k \pm 1$ divisors up to $\lfloor \sqrt{2351047} \rfloor = 1{,}533$ across $40$ buckets of $25$ primes.
    - Removing the upper-half residue sets $A_i = \mathrm{image}([(p_i + 1) / 2, p_i)) \subseteq \mathbb{Z} / p_i \mathbb{Z}$ ($|A_i| = \lfloor p_i / 2 \rfloor$) preserves every integer in the five pairwise-disjoint Moiré intervals
      $$I_k := [k \cdot 2{,}351{,}047 + 1,\ k \cdot 2{,}336{,}189 + 1{,}168{,}094] \subseteq [1, 12{,}000{,}000] \qquad (k \in \{0, 1, 2, 3, 4\}),$$
      because for every $x \in I_k$ and every $i \in \{0, \dots, 999\}$, $0 < x - k p_i \le k (p_{999} - p_0) + 1{,}168{,}094 < (p_i + 1) / 2$, so $x \bmod p_i < (p_i + 1) / 2$ and $(x : \mathrm{ZMod}\ p_i) \notin A_i$.
    - Summing $|I_0| + |I_1| + |I_2| + |I_3| + |I_4| = 1{,}168{,}094 + 1{,}153{,}236 + 1{,}138{,}378 + 1{,}123{,}520 + 1{,}108{,}662 = 5{,}691{,}890$ yields $10 \cdot |\text{remaining}| \ge 56{,}918{,}900 > 12{,}000{,}000 = N$.

---

### 1.2 Universal Degree-2 Matching & Well-Total-Domination Theorem (`GraphConjecture326.conjecture326`)

- **Exact Lean Conclusion (`Solution.lean`):**
  For every connected finite simple graph `G : SimpleGraph α` on `1 < Fintype.card α` vertices satisfying `3 * G.matchingNumber ≤ ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)`, `IsWellTotallyDominated G` holds.
- **Proof Architecture (`WowiiWave12Proofs.lean`):**
  1. **Triangle-Free $\Delta \le 2$ Matching Inequality (`triangle_free_deg_le_two_matching`):** By strong induction on $|E(H)|$ using the pair-deletion subgraph `delPairGraph H u v`, every triangle-free graph $H$ with $\Delta(H) \le 2$ admits a matching of size $k$ with $|E(H)| \le 3k$, and strictly $|E(H)| < 3k$ whenever $E(H) \ne \emptyset$ (deleting an edge incident to a degree-$1$ vertex removes $\le 2$ edges; if all non-isolated vertices have degree $2$, triangle-freeness guarantees a surviving third edge in `delPairGraph H u v` so strict inequality propagates).
  2. **Rigidity to $K_3$:** Connectedness and $n > 1$ give $\mu(G) \ge 1$, so $H = G[S_2]$ is nonempty. If $H$ were triangle-free, any matching of $H$ lifts to $G$ (`card_le_matchingNumberMirror_of_pairs`), giving $|E(H)| < 3 \mu(G)$, contradicting $3 \mu(G) \le |E(H)|$. Thus $H$ contains a triangle $\{u, v, w\}$ whose vertices each have degree $2$ in $G$. Walk induction shows $\{u, v, w\} = V(G)$, so $G \cong K_3$, where every minimal total dominating set has cardinality $2$.

---

### 1.3 Ten Structural Counterexamples Completing Solved `WrittenOnTheWallII`

| Theorem (`WrittenOnTheWallII.*`) | Exact Refuted Inequality | Witness Order & Novelty Note | Verified Invariant Separation |
| :--- | :--- | :--- | :--- |
| `GraphConjecture21.conjecture21` | `⌈2 * avgB⌉ ≤ (b(G) : ℤ)` | `n = 10` (`K_4 ⊔ K_3 ⊔ 3` cover) | `B = {1, 3, 5}`, `avgB = 95/27`, `⌈190/27⌉ = 8 > 7 ≥ b(G)` |
| `GraphConjecture22.conjecture22` | `⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉` | **`n = 15`** (reduced from `42`; **novelty unknown**) | `ediam = 4`, `B = {0, 1, 5, 6, 7, 8}`, `avgB = 168/84 = 2` (`4`), `avgV = 432/210` (`5 > 4`) |
| `GraphConjecture26.conjecture26` | `⌈1 + dd(G)^(1/4)⌉ ≤ (b(G) : ℤ)` | **`n = 123`** (`K_{82} ⊔ K_{41}`, reduced from `163`; **novelty unknown**) | Exact degree set `[40, 121]` (`dd = 82`, `⌈1 + 82^(1/4)⌉ = 5 > 4 ≥ b(G)`) |
| `GraphConjecture28.conjecture28` | `dA + dM^(1/4) ≤ G.b` | `n = 8` (two-`K_4` cover) | `A = {4, 5}` (`dA = 3`), `M = {6, 7}` (`dM = 2`), `3 + 2^(1/4) > 4 ≥ b(G)` |
| `GraphConjecture128.conjecture128` | `min(freq(d_0), freq(d_1), Δ(Xᶜ)) ≤ μ(G)` | `n = 6` (minimum-order double star) | `d = [1,1,1,1,3,3]`, `min(4, 4, 3) = 3 > 2 ≥ μ(G)` (`{0, 1}` vertex cover) |
| `GraphConjecture193.conjecture193` | `1 + Σ(Gᶜ) ≤ |M| → HamiltonianPath` | `n = 18` (two-lobe chorded `C_8`) | `λ(v) = 2` (`∀ v`, `|M| = 18 ≥ 1 + 15`), non-traceable via bridge parity & triangle saturation |
| `GraphConjecture202.conjecture202` | `λ_max(G) ≤ κ(G) → HamiltonianPath` | `n = 18` (shared two-lobe chorded `C_8`) | `λ_max = 2 ≤ 2 ≤ κ(G)` (all `18` vertex-deleted subgraphs connected), non-traceable |
| `GraphConjecture204.conjecture204` | `2 + median(Gᶜ) ≤ circ_ind(G) → HamiltonianPath` | `n = 8` (`3 × 5` bipartite) | `d(Gᶜ) = [3,3,3,4,4,5,5,5]` (`median = 4`), induced `C_6` (`6 ≥ 6`), `4`-pair pigeonhole non-traceable |
| `GraphConjecture212.conjecture212` | `2 * (median(Gᶜ) - 1) ≤ |N(A) \ A| → HamiltonianPath` | `n = 11` (`{9, 10}` `2`-cut isolating `{2, 3, 4}`) | `median(Gᶜ) = 4`, `A = {1..5}`, `|N(A) \ A| = 6 ≥ 6`, `2`-cut non-traceable |
| `GraphConjecture401a.conjecture401a` | `γ_2(G) ≤ 1 + ⌊T_max / disp_avg⌋` | `n = 19` (Zixuan He `8`-leaf clique-halfgraph) | `γ_2(G) ≥ 8 + 2 = 10 > 9 = 1 + ⌊35 / (74 / 19)⌋` |

> **Minimality & Theoretical Note on Conjecture 26:** Any graph with $b(G) \le 3$ has $\alpha(G) \le 2$; if $\mathrm{dd}(G) \ge 4$, no two complement edges can be disjoint (otherwise their four endpoints induce a $K_4$-free, Triangle-checkable $4$-vertex bipartite subgraph or violate $b(G) \le 3$), forcing $\mu(G^{\mathsf{c}}) \le 1$ and $\mathrm{dd}(G) \le 3 < 17$. Consequently, every counterexample to Conjecture 26 requires $b(G) \ge 4$ and $\mathrm{dd}(G) \ge 3^4 + 1 = 82$. Realizing $82$ distinct degrees `[40, 121]` across $K_{82} \sqcup K_{41}$ via half-graph cross-edges $a_i \sim b_{82 + j} \iff i + 82 < 82 + j$ achieves $n = 123$ (saving $40$ vertices over the $163$-vertex $K_{82} \sqcup K_{81}$ construction).

---

## 2. Specification & Multi-Kernel Audit Summary

1. **Upstream Definition & Theorem-Signature Alignment:**
   All copied `SimpleGraph` helper definitions (`SimpleGraph.matchingNumber`, `indepNeighborsCard`, `internalEdges`, `IsTotalDominatingSet`, `IsMinimalTotalDominatingSet`, `IsWellTotallyDominated`, `maxEccentricityVertices`, `averageDistance`, `largestInducedBipartiteSubgraphSize`, `b`, `degreeSequence`, `vertexConnectivity`, `IsKDominating`, `kDominationNumber`) and all eleven `WrittenOnTheWallII` theorem signatures in `Challenge.lean` and `Solution.lean` match `google-deepmind/formal-conjectures` commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88` character-for-character, while `Green44.green_44_disproved` states and proves the logical negation (disproof) of the pinned upstream `@[question]` declaration `Green44.green_44`.
2. **Non-Vacuity of `sInf` / `sSup` Bounds:**
   Every conditionally complete lattice invariant (`matchingNumber` over `ℝ`, `largestInducedBipartiteSubgraphSize`, `vertexConnectivity`, `kDominationNumber`, induced circumference `sSup`, and `dA` / `dM` `sInf`) is discharged with explicit `BddAbove` / `Nonempty` witnesses so no bound relies on Lean's `0` default for unbounded/empty `sSup` or `sInf`.
3. **Zero `native_decide` & Fresh Kernel Replay:**
   - `Audit.lean` verifies byte-for-byte declaration-skeleton equality between `Challenge.lean` and `Solution.lean` and prints `#print axioms` for all $12$ theorems (`[propext, Classical.choice, Quot.sound]`).
   - Independent replay via `lake env leanchecker --fresh Solution` passed with exit code `0` (`0` constant mismatches, `0` `sorry`, `0` `admit`, `0` `native_decide`).
