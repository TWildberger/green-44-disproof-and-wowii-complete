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
import Green44DisproofProofs
import WowiiWave12Proofs

/-!
# Supercritical Disproof of Ben Green's Open Problem #44 & Five Structural Counterexamples in Written on the Wall II (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges all six public theorems
(`Green44.green_44_disproved`, `conjecture22`, `conjecture26`, `conjecture193`, `conjecture202`,
and `conjecture401a`) via `Green44DisproofProofs` and `WowiiWave12Proofs`.
-/

@[expose] public section

namespace SimpleGraph

section Independence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Independence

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
  exact Green44DisproofProofs.green_44_disproved_proof

end Green44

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
  exact WowiiWave12Proofs.conjecture22_proof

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
  exact WowiiWave12Proofs.conjecture26_proof

end WrittenOnTheWallII.GraphConjecture26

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
  exact WowiiWave12Proofs.conjecture193_proof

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
  exact WowiiWave12Proofs.conjecture202_proof

end WrittenOnTheWallII.GraphConjecture202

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
  exact WowiiWave12Proofs.conjecture401a_proof

end WrittenOnTheWallII.GraphConjecture401a
