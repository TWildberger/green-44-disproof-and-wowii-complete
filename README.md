# Supercritical Disproof of Ben Green's Open Problem 44 & Final 11-Theorem Written on the Wall II Completion (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) proving twelve public theorems relative to [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88) commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88` (`Green44.green_44_disproved` disproving the pinned upstream `@[question]` declaration `Green44.green_44`, plus character-for-character proofs of all eleven target `WrittenOnTheWallII` theorem signatures and copied helper definitions), with `0` proof placeholders, `0` custom axioms, and `0` `native_decide`.

## Verified Public Theorems (`comparator.json`)

1. **`Green44.green_44_disproved`** (*Refutation of Ben Green, 100 Open Problems, Problem 44; counterexample novelty unknown*):
   Proves `¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))), ... → (p 999) ^ 10 < N ^ 9 → (∀ i, (A i).card = (p i) / 2) → 10 * remaining.card ≤ N)` from `FormalConjectures/GreensOpenProblems/44.lean`. At supercritical scale $N = 12{,}000{,}000 > 5^{10} = 9{,}765{,}625$ (where $N^{9/10} < N / 5$, so no single pre-modulus interval can exceed $N / 10$), taking the top $1{,}000$ primes $p_0 = 2{,}336{,}189 < \dots < p_{999} = 2{,}351{,}047$ below $N^{9/10}$ and removing the upper-half residue intervals $A_i = \mathrm{image}([\lceil p_i / 2 \rceil, p_i))$ leaves five pairwise-disjoint Archimedean Moiré intervals $I_k = [k \cdot 2351047 + 1, k \cdot 2336189 + 1168094]$ ($k \in \{0, 1, 2, 3, 4\}$) containing $5{,}691{,}890$ unsieved integers ($47.43\% > 10\%$).
2. **`WrittenOnTheWallII.GraphConjecture326.conjecture326`** (*Universal structural theorem*):
   Proves that for every connected finite simple graph $G$ on $n > 1$ vertices, `3 * G.matchingNumber ≤ ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)` implies `IsWellTotallyDominated G`. Every nonempty triangle-free subgraph $H$ with $\Delta(H) \le 2$ admits a matching of size $k$ with $|E(H)| < 3k$, forcing $G[S_2]$ to contain a triangle of degree-$2$ vertices and hence $G \cong K_3$, whose minimal total dominating sets all have cardinality $2$.
3. **`WrittenOnTheWallII.GraphConjecture21.conjecture21`** (*`10`-vertex counterexample*):
   Proves `¬ ∀ α G, G.Connected → ⌈2 * avgB⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ)` via a $10$-vertex connected graph covered by $K_4 \sqcup K_3 \sqcup \{2, 3, 6\}$, where $b(G) \le 2 + 2 + 3 = 7$ while $B = \{1, 3, 5\}$ gives $\mathrm{avgB} = 95 / 27$ and $\lceil 190 / 27 \rceil = 8$.
4. **`WrittenOnTheWallII.GraphConjecture22.conjecture22`** (*Newly minimized `15`-vertex counterexample; witness novelty unknown*):
   Proves `¬ ∀ α G, G.Connected → ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉` via a $15$-vertex connected graph (reducing the $42$-vertex upstream construction by $2.8\times$; witness novelty unknown) with diameter $4$, periphery $B = \{0, 1, 5, 6, 7, 8\}$, $\mathrm{avgB} = 168 / 84 = 2$ ($\lceil 2 \cdot \mathrm{avgB} \rceil = 4$), and $\mathrm{averageDistance}(G) = 432 / 210$ ($\lceil 864 / 210 \rceil = 5$).
5. **`WrittenOnTheWallII.GraphConjecture26.conjecture26`** (*Reduced closed-form `123`-vertex counterexample; witness novelty unknown*):
   Proves `¬ ∀ α G, [Nontrivial α] → G.Connected → ⌈1 + dd(G)^(1/4)⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ)` via a closed-form $123$-vertex two-clique graph $K_{82} \sqcup K_{41}$ (reducing the $163$-vertex upstream construction by $40$ vertices; witness novelty unknown) whose exact degree set is `[40, 121]` ($\mathrm{dd}(G) = 82$, $\lceil 1 + 82^{1/4} \rceil = 5$) while two-clique covering bounds $b(G) \le 4$.
6. **`WrittenOnTheWallII.GraphConjecture28.conjecture28`** (*`8`-vertex counterexample*):
   Proves `¬ ∀ α G, G.Connected → (dA : ℝ) + (dM : ℝ)^(1/4) ≤ G.b` via an $8$-vertex two-$K_4$ graph ($b(G) \le 4$) with $A = \{4, 5\}$ at distance $d_A = 3$ and $M = \{6, 7\}$ at distance $d_M = 2$ ($3 + 2^{1/4} > 4$).
7. **`WrittenOnTheWallII.GraphConjecture128.conjecture128`** (*Minimum-order `6`-vertex double-star counterexample*):
   Proves `¬ ∀ α G X, ... → min(min(freq(d_0), freq(d_1)), sup_{Xᶜ} deg) ≤ G.matchingNumber` via the $6$-vertex double star ($X = \{0, 2, 3\}$, $X^{\mathsf{c}} = \{1, 4, 5\}$), where $\min(4, 4, 3) = 3$ while vertex cover $\{0, 1\}$ bounds $\mu(G) \le 2$.
8. **`WrittenOnTheWallII.GraphConjecture193.conjecture193`** (*`18`-vertex two-lobe chorded-$C_8$ counterexample*):
   Proves `¬ ∀ α G, G.Connected → 1 < n → 1 + Σ(Gᶜ) ≤ |M| → ∃ a b p, p.IsHamiltonian` via an $18$-vertex graph of two chorded $8$-cycles joined by length-$2$ bridges $0\text{--}16\text{--}8$ and $4\text{--}17\text{--}12$, where $\lambda(v) = 2$ for every vertex ($|M| = 18 \ge 1 + 15$) and non-traceability follows from degree-$2$ triangle saturation and bridge-crossing parity.
9. **`WrittenOnTheWallII.GraphConjecture202.conjecture202`** (*`18`-vertex $2$-connected counterexample*):
   Proves `¬ ∀ α G, G.Connected → 1 < n → sup_v λ(v) ≤ G.vertexConnectivity → ∃ a b p, p.IsHamiltonian` on the same $18$-vertex witness by certifying $2 \le \kappa(G)$ across all $18$ single-vertex deletions while $\lambda_{\max}(G) = 2$.
10. **`WrittenOnTheWallII.GraphConjecture204.conjecture204`** (*`8`-vertex $3 \times 5$ bipartite counterexample*):
    Proves `¬ ∀ α G, G.Connected → 1 < n → 2 + median(Gᶜ) ≤ circ_ind(G) → ∃ a b p, p.IsHamiltonian` via an $8$-vertex $3 \times 5$ connected bipartite graph with $\mathrm{median}(G^{\mathsf{c}}) = 4$, an explicit induced $C_6$ embedding ($2 + 4 \le 6 \le \mathrm{circ\_ind}(G)$), and $4$-pair bipartite pigeonhole non-traceability.
11. **`WrittenOnTheWallII.GraphConjecture212.conjecture212`** (*`11`-vertex $2$-cut counterexample*):
    Proves `¬ ∀ α G, G.Connected → 1 < n → 2 * (median(Gᶜ) - 1) ≤ (NA \ A).card → ∃ a b p, p.IsHamiltonian` via an $11$-vertex graph with $\mathrm{median}(G^{\mathsf{c}}) = 4$, $A = \{1, 2, 3, 4, 5\}$, $|N(A) \setminus A| = 6 \ge 6$, and a $2$-vertex cut $\{9, 10\}$ isolating $\{2, 3, 4\}$.
12. **`WrittenOnTheWallII.GraphConjecture401a.conjecture401a`** (*Zixuan He's `19`-vertex $8$-leaf clique-halfgraph counterexample*):
    Proves `¬ ∀ α G, G.Connected → 2 < n → (G.kDominationNumber 2 : ℤ) ≤ 1 + ⌊Tmax / disp_avg⌋` by showing structurally that every $2$-dominating set contains all $8$ leaves $\{11, \dots, 18\}$ plus at least $2$ core vertices ($\gamma_2(G) \ge 10$), while $T_{\max} = 35$ and $\sum_v \mathrm{disp}(v) = 74$ give $1 + \lfloor 35 / (74 / 19) \rfloor = 9$.

## Build & Multi-Kernel Verification

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean` and replayed from scratch via `leanchecker --fresh Solution`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry` (outside `Challenge.lean`), `0` `admit`, and `0` `native_decide`.
