/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

/-!
# Supercritical Disproof of Ben Green's Open Problem #44 & Final 11-Theorem Written on the Wall II Completion (`Challenge.lean`)

*References:*
- [Gr24] B. Green, *100 Open Problems* (2024), Problem 44.
- [Er80] P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980), 89–115.
- [DeLaVina] E. DeLaVina, *Written on the Wall II (Conjectures of Graffiti.pc)*.
- [He26] Z. He, *A counterexample to Conjecture 401a of Graffiti.pc*, Zenodo preprint `doi:10.5281/zenodo.24665964`.

Inlines the exact upstream `SimpleGraph` helper definitions from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Matching,Independence,WellTotallyDominated,Eccentricity,VertexDistance,Induced,Degrees,Connectivity,Domination}.lean`,
states `Green44.green_44_disproved` as the logical negation (disproof) of the pinned upstream
`@[question]` declaration `Green44.green_44`, and states the eleven remaining solved
`WrittenOnTheWallII` theorems (`conjecture326`, `conjecture21`, `conjecture22`, `conjecture26`,
`conjecture28`, `conjecture128`, `conjecture193`, `conjecture202`, `conjecture204`,
`conjecture212`, and `conjecture401a`) matching their pinned upstream theorem signatures
character-for-character at `google-deepmind/formal-conjectures` commit
`e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88` over stock Mathlib `v4.36.0`.
-/

@[expose] public section

namespace SimpleGraph

section Matching

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end Matching

section Independence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

end Independence

section WellTotallyDominated

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `S` is a total dominating set of `G` if every vertex has a neighbor in `S`. -/
def IsTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v : α, ∃ w ∈ S, G.Adj v w

/-- A total dominating set `S` is minimal if no proper subset of `S` is also a
total dominating set. -/
def IsMinimalTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  IsTotalDominatingSet G S ∧
  ∀ T : Finset α, T ⊂ S → ¬IsTotalDominatingSet G T

/-- A graph `G` is well totally dominated if every minimal total dominating set
has the same cardinality. -/
def IsWellTotallyDominated (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ S T : Finset α,
    IsMinimalTotalDominatingSet G S →
    IsMinimalTotalDominatingSet G T →
    S.card = T.card

end WellTotallyDominated

section EccentricityAndDistance

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- Average distance of `G`. -/
noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

end EccentricityAndDistance

section InducedBipartite

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end InducedBipartite

section DegreesAndConnectivity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

end DegreesAndConnectivity

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end Domination

end SimpleGraph

namespace Green44

open scoped Nat

/--
Disproof of Green's Open Problem 44 (`FormalConjectures/GreensOpenProblems/44.lean`):
it is NOT true for all `N`, strictly increasing `1000`-tuples of primes `p` with
`(p 999)^10 < N^9`, and half-residue sets `A i` (`(A i).card = (p i) / 2`) that the unsieved set in
`[1, N]` has cardinality at most `N / 10`.
-/
theorem green_44_disproved :
    ¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N) := by
  sorry

end Green44

namespace WrittenOnTheWallII.GraphConjecture326

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII Conjecture 326: Let `G` be a simple connected graph on `n > 1` vertices, and let `S` be the
set of vertices of degree `2`. If `3 * G.matchingNumber ≤ |E(G[S])|`, then `G` is well totally
dominated.
-/
theorem conjecture326 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : 3 * G.matchingNumber ≤
      ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)) :
    IsWellTotallyDominated G := by
  sorry

end WrittenOnTheWallII.GraphConjecture326

namespace WrittenOnTheWallII.GraphConjecture21

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 21 claims that for a simple connected graph `G`,
`⌈2 * dist_avg(B, V)⌉ ≤ b(G)`.
-/
theorem conjecture21 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * avgB⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture21

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 22 claims that for a simple connected graph `G`,
`⌈2 * dist_avg(V)⌉ ≤ ⌈2 * dist_avg(B, V)⌉`.
-/
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture22

namespace WrittenOnTheWallII.GraphConjecture26

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 26 claims that for a nontrivial simple connected graph `G`,
`⌈1 + dd(G)^(1/4)⌉ ≤ b(G)`.
-/
theorem conjecture26 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture26

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 28 claims that for a simple connected graph `G`,
`dist_min(A) + dist_min(M)^(1/4) ≤ b(G)`.
-/
theorem conjecture28 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := by
  sorry

end WrittenOnTheWallII.GraphConjecture28

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/--
WOWII Conjecture 128 claims that for a connected bipartite graph `G` with sides `X` and `Xᶜ`,
`|X| ≤ |Xᶜ|`, `min(freq(δ), freq(σ), Δ(Xᶜ)) ≤ μ(G)`.
-/
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture128

namespace WrittenOnTheWallII.GraphConjecture193

open SimpleGraph

/--
WOWII Conjecture 193 claims that a simple connected graph `G` on `n > 1` vertices has a Hamiltonian
path if `1 + Σ(Gᶜ) ≤ |{v : λ(v) = λ_max(G)}|`.
-/
theorem conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture193

namespace WrittenOnTheWallII.GraphConjecture202

open SimpleGraph

/--
WOWII Conjecture 202 claims that a simple connected graph `G` on `n > 1` vertices has a Hamiltonian
path if `λ_max(G) ≤ κ(G)`.
-/
theorem conjecture202 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.vertexConnectivity →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture202

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

/--
WOWII Conjecture 204 claims that a simple connected graph `G` on `n > 1` vertices has a Hamiltonian
path if `2 + median(Gᶜ) ≤ circ_ind(G)`.
-/
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture204

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

/--
WOWII Conjecture 212 claims that a simple connected graph `G` on `n > 1` vertices has a Hamiltonian
path if `2 * (median(Gᶜ) - 1) ≤ |N(A) \ A|`.
-/
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture212

namespace WrittenOnTheWallII.GraphConjecture401a

open SimpleGraph

/--
WOWII Conjecture 401a claims that for a simple connected graph `G` on `n > 2` vertices,
`γ_2(G) ≤ 1 + ⌊T_max / disp_avg⌋`.
-/
theorem conjecture401a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (G.kDominationNumber 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture401a
