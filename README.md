# Supercritical Disproof of Ben Green's Open Problem 44 & Five Structural Counterexamples in Written on the Wall II (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) proving six public theorems relative to [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88) commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88` (`Green44.green_44_disproved` disproving the pinned upstream `@[question]` declaration `Green44.green_44`, plus character-for-character proofs of five structural `WrittenOnTheWallII` counterexample theorems — Conjectures 22, 26, 193, 202, and 401a — and their copied helper definitions), with `0` proof placeholders, `0` custom axioms, and `0` `native_decide`.

## Verified Public Theorems (`comparator.json`)

1. **`Green44.green_44_disproved`** (*Refutation of Ben Green, 100 Open Problems, Problem 44; derived by Gemini Carbon under Tyler Wildberger's direction, counterexample novelty unknown*):
   Proves `¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))), ... → (p 999) ^ 10 < N ^ 9 → (∀ i, (A i).card = (p i) / 2) → 10 * remaining.card ≤ N)` from `FormalConjectures/GreensOpenProblems/44.lean`. At supercritical scale $N = 12{,}000{,}000 > 5^{10} = 9{,}765{,}625$ (where $N^{9/10} < N / 5$, so no single pre-modulus interval can exceed $N / 10$), taking the top $1{,}000$ primes $p_0 = 2{,}336{,}189 < \dots < p_{999} = 2{,}351{,}047$ below $N^{9/10}$ and removing the upper-half residue intervals $A_i = \mathrm{image}([\lceil p_i / 2 \rceil, p_i))$ leaves five pairwise-disjoint Archimedean Moiré intervals $I_k = [k \cdot 2351047 + 1, k \cdot 2336189 + 1168094]$ ($k \in \{0, 1, 2, 3, 4\}$) containing $5{,}691{,}890$ unsieved integers ($47.43\% > 10\%$).
2. **`WrittenOnTheWallII.GraphConjecture22.conjecture22`** (*Minimized `15`-vertex diameter-$4$ periphery counterexample found under Tyler Wildberger's direction; witness novelty unknown*):
   Proves `¬ ∀ α G, G.Connected → ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉` via a $15$-vertex connected graph (reducing the $42$-vertex upstream construction by $2.8\times$; witness novelty unknown) with diameter $4$, periphery $B = \{0, 1, 5, 6, 7, 8\}$, $\mathrm{avgB} = 168 / 84 = 2$ ($\lceil 2 \cdot \mathrm{avgB} \rceil = 4$), and $\mathrm{averageDistance}(G) = 432 / 210$ ($\lceil 864 / 210 \rceil = 5$).
3. **`WrittenOnTheWallII.GraphConjecture26.conjecture26`** (*Closed-form `123`-vertex sharp-threshold clique-halfgraph counterexample derived under Tyler Wildberger's direction; witness novelty unknown*):
   Proves `¬ ∀ α G, [Nontrivial α] → G.Connected → ⌈1 + dd(G)^(1/4)⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ)` via a closed-form $123$-vertex clique-halfgraph $K_{82} \sqcup K_{41}$ (reducing the $163$-vertex upstream construction by $40$ vertices at the sharp threshold $b(G) = 4, \mathrm{dd}(G) = 3^4 + 1 = 82$, since $b(G) \le 3$ forces $\mathrm{dd}(G) \le 3$; witness novelty unknown) whose exact degree set is `[40, 121]` ($\lceil 1 + 82^{1/4} \rceil = 5 > 4 \ge b(G)$).
4. **`WrittenOnTheWallII.GraphConjecture193.conjecture193`** (*`18`-vertex $2$-connected uniform-$\lambda$ two-lobe chorded-$C_8$ counterexample*):
   Proves `¬ ∀ α G, G.Connected → 1 < n → 1 + Σ(Gᶜ) ≤ |M| → ∃ a b p, p.IsHamiltonian` via an $18$-vertex graph of two chorded $8$-cycles joined by length-$2$ bridges $0\text{--}16\text{--}8$ and $4\text{--}17\text{--}12$, where $\lambda(v) = 2$ uniformly for every vertex ($|M| = 18 \ge 1 + 15$) and non-traceability follows structurally from degree-$2$ triangle saturation and bridge-crossing parity.
5. **`WrittenOnTheWallII.GraphConjecture202.conjecture202`** (*`18`-vertex $2$-connected uniform-$\lambda$ counterexample*):
   Proves `¬ ∀ α G, G.Connected → 1 < n → sup_v λ(v) ≤ G.vertexConnectivity → ∃ a b p, p.IsHamiltonian` on the same $18$-vertex witness by certifying $2 \le \kappa(G)$ across all $18$ single-vertex deletions while $\lambda_{\max}(G) = 2$.
6. **`WrittenOnTheWallII.GraphConjecture401a.conjecture401a`** (*Zixuan He's published `19`-vertex $8$-leaf clique-halfgraph counterexample, `doi:10.5281/zenodo.24665964`*):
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
