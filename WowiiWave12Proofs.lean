/-
Copyright 2026 Tyler Wildberger.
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
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Final 11-Theorem Completion of Written on the Wall II (`WowiiWave12Proofs.lean`)

Proves all eleven remaining solved theorems in Ermelinda DeLaVina's
*Written on the Wall II (Conjectures of Graffiti.pc)* from `google-deepmind/formal-conjectures`
(`e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`) over stock Mathlib `v4.36.0` with `0` proof
placeholders and `0` compiler-trust tactics:

1. `conjecture326_proof`: Universal proof that for every connected simple graph `G` on `n > 1`
   vertices, `3 * G.matchingNumber ≤ |E(G[S_2])|` forces `G ≅ K_3`, hence `IsWellTotallyDominated G`.
2. `conjecture21_proof`: `10`-vertex counterexample (`K_4 ⊔ K_3 ⊔ 3` clique-cover `b(G) ≤ 7 < 8`).
3. `conjecture22_proof`: Newly minimized `15`-vertex counterexample (reducing upstream's `42`-vertex
   construction by `2.8×`; `⌈2 * avgDist(V)⌉ = 5 > 4 = ⌈2 * avgDist(B, V)⌉`).
4. `conjecture26_proof`: Reduced `123`-vertex two-clique (`K_{82} ⊔ K_{41}`) closed-form
   counterexample (reducing upstream's `163`-vertex construction by `40` vertices; `dd = 82`,
   `⌈1 + 82^(1/4)⌉ = 5 > 4 ≥ b(G)` with zero `decide` enumeration).
5. `conjecture28_proof`: `8`-vertex two-`K_4` counterexample (`3 + 2^(1/4) > 4 ≥ b(G)`).
6. `conjecture128_proof`: Minimum-order `6`-vertex double-star bipartite counterexample
   (`min(4, 4, 3) = 3 > 2 ≥ μ(G)`).
7. `conjecture193_proof` & `conjecture202_proof`: Shared `18`-vertex two-lobe chorded-cycle
   counterexample (`λ(v) = 2` for all `v`, `κ(G) = 2`, `1 + Σ(Gᶜ) = 16 ≤ 18`, non-traceable via
   cut-flip parity and degree-`2` triangle saturation).
8. `conjecture204_proof`: `8`-vertex `3 × 5` bipartite counterexample (`2 + 4 ≤ 6 ≤ circ_ind(G)`).
9. `conjecture212_proof`: `11`-vertex `2`-cut non-traceable counterexample (`2 * (4 - 1) ≤ 6`).
10. `conjecture401a_proof`: `19`-vertex `8`-leaf clique-halfgraph counterexample (Zixuan He 2026;
    `γ_2(G) ≥ 10 > 9 = 1 + ⌊35 / (74 / 19)⌋`).
-/

@[expose] public section

namespace WowiiWave12Proofs

open SimpleGraph

/-! ## Section 1: Transparent Mirrors (`isDefEq` to `Challenge` / `Solution`) -/

section Mirrors

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
noncomputable def matchingNumberMirror (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

noncomputable def indepNeighborsCardMirror (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

def internalEdgesMirror (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

def IsTotalDominatingSetMirror (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v : α, ∃ w ∈ S, G.Adj v w

def IsMinimalTotalDominatingSetMirror (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) : Prop :=
  IsTotalDominatingSetMirror G S ∧
  ∀ T : Finset α, T ⊂ S → ¬IsTotalDominatingSetMirror G T

def IsWellTotallyDominatedMirror (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ S T : Finset α,
    IsMinimalTotalDominatingSetMirror G S →
    IsMinimalTotalDominatingSetMirror G T →
    S.card = T.card

noncomputable def maxEccentricityVerticesMirror (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

noncomputable def averageDistanceMirror (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

noncomputable def largestInducedBipartiteMirror (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def bMirror (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteMirror G : ℝ)

noncomputable def degreeSequenceMirror (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

noncomputable def vertexConnectivityMirror {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

def IsKDominatingMirror (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

noncomputable def kDominationNumberMirror (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominatingMirror G k D ∧ D.card = n}

end Mirrors

/-! ## Section 2: Universal Structural Proof of `GraphConjecture326.conjecture326` -/

section Conjecture326

lemma card_le_matchingNumberMirror_of_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (a b : Fin k → α)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdisj : ∀ i j : Fin k, a i ≠ b j)
    (hadj : ∀ i : Fin k, G.Adj (a i) (b i)) :
    (k : ℝ) ≤ matchingNumberMirror G := by
  classical
  let M : Subgraph G :=
    { verts := {v | (∃ i, v = a i) ∨ (∃ i, v = b i)}
      Adj := fun u v => ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)
      adj_sub := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj i
        · exact (hadj i).symm
      edge_vert := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      symm := ⟨fun _ _ ⟨i, h⟩ => by
        rcases h with h | h
        · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩⟩ }
  have hM_match : M.IsMatching := by
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨b i, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨haij, rfl⟩ | ⟨haibj, rfl⟩⟩
      · rw [ha haij]
      · exact False.elim (hdisj i j haibj)
    · refine ⟨a i, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨hbiaj, rfl⟩ | ⟨hbij, rfl⟩⟩
      · exact False.elim (hdisj j i hbiaj.symm)
      · rw [hb hbij]
  let edgeImg : Finset (Sym2 α) := Finset.univ.image (fun i : Fin k => s(a i, b i))
  have hinj_edge : Function.Injective (fun i : Fin k => s(a i, b i)) := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha h1
    · exact False.elim (hdisj i j h1)
  have hcard_img : edgeImg.card = k := by
    rw [Finset.card_image_of_injective _ hinj_edge, Finset.card_fin]
  have hsub_edges : edgeImg ⊆ M.edgeSet.toFinset := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    rw [Set.mem_toFinset, Subgraph.mem_edgeSet]
    exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hk_le : k ≤ M.edgeSet.toFinset.card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub_edges
  have hM_le : (M.edgeSet.toFinset.card : ℝ) ≤ matchingNumberMirror G := by
    unfold matchingNumberMirror
    apply le_csSup
    · refine ⟨(Fintype.card (Sym2 α) : ℝ), ?_⟩
      rintro r ⟨M', -, rfl⟩
      change (M'.edgeSet.toFinset.card : ℝ) ≤ (Fintype.card (Sym2 α) : ℝ)
      exact Nat.cast_le.mpr (Finset.card_le_univ M'.edgeSet.toFinset)
    · exact ⟨M, hM_match, rfl⟩
  exact le_trans (by exact_mod_cast hk_le) hM_le

/-- Spanning subgraph obtained by deleting all edges incident to `u` or `v`. -/
def delPairGraph {α : Type*} (H : SimpleGraph α) (u v : α) : SimpleGraph α where
  Adj x y := x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ H.Adj x y
  symm.symm _ _ h := ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
  loopless.irrefl x h := H.loopless.irrefl x h.2.2.2.2

instance instDecidableRelDelPairGraph {α : Type*} [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (u v : α) :
    DecidableRel (delPairGraph H u v).Adj :=
  fun x y => by unfold delPairGraph; dsimp only; infer_instance

private lemma delPairGraph_le {α : Type*} (H : SimpleGraph α) (u v : α) :
    delPairGraph H u v ≤ H := fun _ _ h => h.2.2.2.2

private lemma delPairGraph_edge_accounting {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {u v : α} (huv : H.Adj u v) :
    (delPairGraph H u v).edgeFinset.card < H.edgeFinset.card ∧
      H.edgeFinset.card ≤ (delPairGraph H u v).edgeFinset.card + ((H.degree u - 1) + H.degree v) := by
  have hsub : (delPairGraph H u v).edgeFinset ⊆ H.edgeFinset :=
    SimpleGraph.edgeFinset_mono (delPairGraph_le H u v)
  have huv_in : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have huv_out : s(u, v) ∉ (delPairGraph H u v).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    intro h
    exact h.1 rfl
  have hlt : (delPairGraph H u v).edgeFinset.card < H.edgeFinset.card :=
    Finset.card_lt_card ⟨hsub, fun h => huv_out (h huv_in)⟩
  let Eu : Finset (Sym2 α) := ((H.neighborFinset u).erase v).image (fun z => s(u, z))
  let Ev : Finset (Sym2 α) := (H.neighborFinset v).image (fun z => s(v, z))
  have hsdiff_sub : H.edgeFinset \ (delPairGraph H u v).edgeFinset ⊆ Eu ∪ Ev := by
    intro e he
    obtain ⟨heH, heH'⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeFinset] at heH heH'
      by_cases hxv : x = v
      · subst hxv
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, (H.mem_neighborFinset x y).mpr heH, rfl⟩)
      · by_cases hyv : y = v
        · subst hyv
          refine Finset.mem_union_right _ ?_
          rw [Sym2.eq_swap]
          exact Finset.mem_image.mpr ⟨x, (H.mem_neighborFinset y x).mpr heH.symm, rfl⟩
        · by_cases hxu : x = u
          · subst hxu
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr
                ⟨hyv, (H.mem_neighborFinset x y).mpr heH⟩, rfl⟩)
          · have hyu : y = u := by
              by_contra hyu
              exact heH' ⟨hxu, hxv, hyu, hyv, heH⟩
            subst hyu
            refine Finset.mem_union_left _ ?_
            rw [Sym2.eq_swap]
            exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr
              ⟨hxv, (H.mem_neighborFinset y x).mpr heH.symm⟩, rfl⟩
  have hEu_card : Eu.card ≤ H.degree u - 1 := by
    calc Eu.card
        ≤ ((H.neighborFinset u).erase v).card := Finset.card_image_le
      _ = (H.neighborFinset u).card - 1 :=
          Finset.card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv)
      _ = H.degree u - 1 := by rw [H.card_neighborFinset_eq_degree u]
  have hEv_card : Ev.card ≤ H.degree v := by
    calc Ev.card
        ≤ (H.neighborFinset v).card := Finset.card_image_le
      _ = H.degree v := H.card_neighborFinset_eq_degree v
  have hsdiff_le :
      (H.edgeFinset \ (delPairGraph H u v).edgeFinset).card ≤ (H.degree u - 1) + H.degree v := by
    calc (H.edgeFinset \ (delPairGraph H u v).edgeFinset).card
        ≤ (Eu ∪ Ev).card := Finset.card_le_card hsdiff_sub
      _ ≤ Eu.card + Ev.card := Finset.card_union_le _ _
      _ ≤ (H.degree u - 1) + H.degree v := Nat.add_le_add hEu_card hEv_card
  have heq :
      (H.edgeFinset \ (delPairGraph H u v).edgeFinset).card +
        (delPairGraph H u v).edgeFinset.card = H.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  exact ⟨hlt, by omega⟩

/-- Every triangle-free graph `H` of maximum degree `≤ 2` admits a matching of size `k` with
`|E(H)| ≤ 3k`, and strictly `|E(H)| < 3k` whenever `H` has at least one edge. -/
private lemma triangle_free_deg_le_two_matching {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (H : SimpleGraph α) [DecidableRel H.Adj],
      H.edgeFinset.card ≤ m →
      (∀ x : α, H.degree x ≤ 2) →
      (∀ x y z : α, H.Adj x y → H.Adj y z → ¬ H.Adj x z) →
      ∃ (k : ℕ) (a b : Fin k → α),
        Function.Injective a ∧ Function.Injective b ∧
        (∀ i j : Fin k, a i ≠ b j) ∧ (∀ i : Fin k, H.Adj (a i) (b i)) ∧
        H.edgeFinset.card ≤ 3 * k ∧
        (H.edgeFinset.Nonempty → H.edgeFinset.card < 3 * k) := by
  intro m
  induction m with
  | zero =>
    intro H _ hm _ _
    have hemp : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    refine ⟨0, Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hemp], ?_⟩
    intro hne
    rw [hemp] at hne
    exact False.elim (Finset.not_nonempty_empty hne)
  | succ m ih =>
    intro H _ hm hdeg htri
    by_cases hne : H.edgeFinset.Nonempty
    · by_cases hdeg1 : ∃ u : α, H.degree u = 1
      · -- Branch 1: pick degree-1 vertex `u`, removing `≤ (1 - 1) + 2 = 2` edges!
        obtain ⟨u, hu1⟩ := hdeg1
        have hnb_pos : 0 < (H.neighborFinset u).card := by
          rw [H.card_neighborFinset_eq_degree u, hu1]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hnb_pos
        have huv : H.Adj u v := (H.mem_neighborFinset u v).mp hv
        obtain ⟨hlt, hbound⟩ := delPairGraph_edge_accounting H huv
        have hdeg' : ∀ x : α, (delPairGraph H u v).degree x ≤ 2 := fun x =>
          le_trans (SimpleGraph.degree_le_of_le (delPairGraph_le H u v)) (hdeg x)
        have htri' : ∀ x y z : α,
            (delPairGraph H u v).Adj x y → (delPairGraph H u v).Adj y z →
              ¬ (delPairGraph H u v).Adj x z :=
          fun x y z h1 h2 h3 => htri x y z h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
        obtain ⟨k', a', b', ha', hb', hdisj', hadj', hle', -⟩ :=
          ih (delPairGraph H u v) (by omega) hdeg' htri'
        let a : Fin (k' + 1) → α := Fin.cases u a'
        let b : Fin (k' + 1) → α := Fin.cases v b'
        have hua' : ∀ i : Fin k', u ≠ a' i := fun i h => (hadj' i).1 h.symm
        have hub' : ∀ i : Fin k', u ≠ b' i := fun i h => (hadj' i).2.2.1 h.symm
        have hva' : ∀ i : Fin k', a' i ≠ v := fun i => (hadj' i).2.1
        have hvb' : ∀ i : Fin k', v ≠ b' i := fun i h => (hadj' i).2.2.2.1 h.symm
        refine ⟨k' + 1, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          refine Fin.cases (motive := fun i => ∀ j, a i = a j → i = j) ?_ ?_ i j hij
          · intro j hj
            refine Fin.cases (fun _ => rfl) (fun j' hj' => False.elim (hua' j' hj')) j hj
          · intro i' j hj
            refine Fin.cases (fun hj' => False.elim (hua' i' hj'.symm))
              (fun j' hj' => congrArg Fin.succ (ha' hj')) j hj
        · intro i j hij
          refine Fin.cases (motive := fun i => ∀ j, b i = b j → i = j) ?_ ?_ i j hij
          · intro j hj
            refine Fin.cases (fun _ => rfl) (fun j' hj' => False.elim (hvb' j' hj')) j hj
          · intro i' j hj
            refine Fin.cases (fun hj' => False.elim (hvb' i' hj'.symm))
              (fun j' hj' => congrArg Fin.succ (hb' hj')) j hj
        · intro i j
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases (H.ne_of_adj huv) (fun j' => hub' j') j
          · intro i'
            refine Fin.cases (hva' i') (fun j' => hdisj' i' j') j
        · intro i
          refine Fin.cases huv (fun i' => (hadj' i').2.2.2.2) i
        · have hdv : H.degree v ≤ 2 := hdeg v
          omega
        · intro _
          have hdv : H.degree v ≤ 2 := hdeg v
          omega
      · -- Branch 2: every vertex has degree 0 or 2; deleting `s(u, v)` leaves a nonempty `H'`!
        push Not at hdeg1
        obtain ⟨e, he⟩ := hne
        have hex_adj : ∃ u v : α, H.Adj u v := by
          induction e using Sym2.ind with
          | h u v => exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he⟩
        obtain ⟨u, v, huv⟩ := hex_adj
        have hdu2 : H.degree u = 2 := by
          have h1 : 1 ≤ H.degree u := by
            rw [← H.card_neighborFinset_eq_degree u]
            exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
          have h2 := hdeg u
          have hne1 := hdeg1 u
          omega
        have her_u : ((H.neighborFinset u).erase v).card = 1 := by
          rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv),
            H.card_neighborFinset_eq_degree u, hdu2]
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by rw [her_u]; omega)
        have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
        have huw : H.Adj u w := (H.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw_mem).2
        have hnvw : ¬ H.Adj v w := htri v u w huv.symm huw
        have hdw2 : H.degree w = 2 := by
          have h1 : 1 ≤ H.degree w := by
            rw [← H.card_neighborFinset_eq_degree w]
            exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset w u).mpr huw.symm⟩
          have h2 := hdeg w
          have hne1 := hdeg1 w
          omega
        have her_w : ((H.neighborFinset w).erase u).card = 1 := by
          rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w u).mpr huw.symm),
            H.card_neighborFinset_eq_degree w, hdw2]
        obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp (by rw [her_w]; omega)
        have htu : t ≠ u := (Finset.mem_erase.mp ht_mem).1
        have hwt : H.Adj w t := (H.mem_neighborFinset w t).mp (Finset.mem_erase.mp ht_mem).2
        have htv : t ≠ v := fun h => hnvw (h ▸ hwt.symm)
        have hH'_ne : (delPairGraph H u v).edgeFinset.Nonempty :=
          ⟨s(w, t), SimpleGraph.mem_edgeFinset.mpr ⟨H.ne_of_adj huw.symm, hwv, htu, htv, hwt⟩⟩
        obtain ⟨hlt, hbound⟩ := delPairGraph_edge_accounting H huv
        have hdeg' : ∀ x : α, (delPairGraph H u v).degree x ≤ 2 := fun x =>
          le_trans (SimpleGraph.degree_le_of_le (delPairGraph_le H u v)) (hdeg x)
        have htri' : ∀ x y z : α,
            (delPairGraph H u v).Adj x y → (delPairGraph H u v).Adj y z →
              ¬ (delPairGraph H u v).Adj x z :=
          fun x y z h1 h2 h3 => htri x y z h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
        obtain ⟨k', a', b', ha', hb', hdisj', hadj', -, hstrict'⟩ :=
          ih (delPairGraph H u v) (by omega) hdeg' htri'
        have hlt_k' : (delPairGraph H u v).edgeFinset.card < 3 * k' := hstrict' hH'_ne
        let a : Fin (k' + 1) → α := Fin.cases u a'
        let b : Fin (k' + 1) → α := Fin.cases v b'
        have hua' : ∀ i : Fin k', u ≠ a' i := fun i h => (hadj' i).1 h.symm
        have hub' : ∀ i : Fin k', u ≠ b' i := fun i h => (hadj' i).2.2.1 h.symm
        have hva' : ∀ i : Fin k', a' i ≠ v := fun i => (hadj' i).2.1
        have hvb' : ∀ i : Fin k', v ≠ b' i := fun i h => (hadj' i).2.2.2.1 h.symm
        refine ⟨k' + 1, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          refine Fin.cases (motive := fun i => ∀ j, a i = a j → i = j) ?_ ?_ i j hij
          · intro j hj
            refine Fin.cases (fun _ => rfl) (fun j' hj' => False.elim (hua' j' hj')) j hj
          · intro i' j hj
            refine Fin.cases (fun hj' => False.elim (hua' i' hj'.symm))
              (fun j' hj' => congrArg Fin.succ (ha' hj')) j hj
        · intro i j hij
          refine Fin.cases (motive := fun i => ∀ j, b i = b j → i = j) ?_ ?_ i j hij
          · intro j hj
            refine Fin.cases (fun _ => rfl) (fun j' hj' => False.elim (hvb' j' hj')) j hj
          · intro i' j hj
            refine Fin.cases (fun hj' => False.elim (hvb' i' hj'.symm))
              (fun j' hj' => congrArg Fin.succ (hb' hj')) j hj
        · intro i j
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases (H.ne_of_adj huv) (fun j' => hub' j') j
          · intro i'
            refine Fin.cases (hva' i') (fun j' => hdisj' i' j') j
        · intro i
          refine Fin.cases huv (fun i' => (hadj' i').2.2.2.2) i
        · have hdu : H.degree u ≤ 2 := hdeg u
          have hdv : H.degree v ≤ 2 := hdeg v
          omega
        · intro _
          have hdu : H.degree u ≤ 2 := hdeg u
          have hdv : H.degree v ≤ 2 := hdeg v
          omega
    · have hemp : H.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨0, Fin.elim0, Fin.elim0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hemp], fun h => False.elim (hne h)⟩

theorem conjecture326_proof {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : 3 * matchingNumberMirror G ≤
      ((internalEdgesMirror G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)) :
    IsWellTotallyDominatedMirror G := by
  classical
  set S : Finset α := Finset.univ.filter fun v => G.degree v = 2
  let H : SimpleGraph α :=
    { Adj := fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y
      symm.symm := fun _ _ hxy => ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
      loopless.irrefl := fun x hx => G.loopless.irrefl x hx.2.2 }
  have hH_edges : H.edgeFinset = internalEdgesMirror G S := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeFinset, internalEdgesMirror, Finset.mem_filter,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨hxS, hyS, hxy⟩
        refine ⟨hxy, ?_⟩
        intro z hz
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      · rintro ⟨hxy, hsub⟩
        exact ⟨hsub (by simp), hsub (by simp), hxy⟩
  have hH_deg : ∀ x : α, H.degree x ≤ 2 := by
    intro x
    by_cases hxS : x ∈ S
    · have hle : H.degree x ≤ G.degree x :=
        SimpleGraph.degree_le_of_le (fun _ _ hxy => hxy.2.2)
      have hx2 : G.degree x = 2 := (Finset.mem_filter.mp hxS).2
      omega
    · have hemp : H.neighborFinset x = ∅ := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hxy
        exact hxS hxy.1
      rw [← H.card_neighborFinset_eq_degree, hemp, Finset.card_empty]
      omega
  -- Since `G` is connected and `1 < Fintype.card α`, `G` has an edge, so `1 ≤ matchingNumberMirror G`.
  obtain ⟨a₀, b₀, hab₀_ne⟩ := Fintype.exists_pair_of_one_lt_card hn
  obtain ⟨p₀⟩ := h.preconnected a₀ b₀
  have hex_edge : ∃ x₀ y₀ : α, G.Adj x₀ y₀ := by
    cases p₀ with
    | nil => exact False.elim (hab₀_ne rfl)
    | @cons _ c₀ _ hxc _ => exact ⟨a₀, c₀, hxc⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := hex_edge
  have hmu_ge1 : (1 : ℝ) ≤ matchingNumberMirror G := by
    have := card_le_matchingNumberMirror_of_pairs G (k := 1) (fun _ => x₀) (fun _ => y₀)
      (fun i j _ => Subsingleton.elim i j)
      (fun i j _ => Subsingleton.elim i j)
      (fun _ _ => G.ne_of_adj hxy₀)
      (fun _ => hxy₀)
    simpa using this
  have hH_ne : H.edgeFinset.Nonempty := by
    rw [hH_edges]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hG
    linarith
  -- `H` cannot be triangle-free, otherwise `|E(H)| < 3 * k ≤ 3 * matchingNumberMirror G`.
  have h_has_tri : ∃ u v w : α, H.Adj u v ∧ H.Adj v w ∧ H.Adj u w := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k, a, b, ha, hb, hdisj, hadj, -, hstrict⟩ :=
      triangle_free_deg_le_two_matching H.edgeFinset.card H le_rfl hH_deg hnot
    have hlt3k : H.edgeFinset.card < 3 * k := hstrict hH_ne
    have hk_le_mu : (k : ℝ) ≤ matchingNumberMirror G :=
      card_le_matchingNumberMirror_of_pairs G a b ha hb hdisj (fun i => (hadj i).2.2)
    rw [← hH_edges] at hG
    have hltR : (H.edgeFinset.card : ℝ) < 3 * (k : ℝ) := by exact_mod_cast hlt3k
    linarith
  obtain ⟨u, v, w, huvH, hvwH, huwH⟩ := h_has_tri
  have huS : G.degree u = 2 := (Finset.mem_filter.mp huvH.1).2
  have hvS : G.degree v = 2 := (Finset.mem_filter.mp huvH.2.1).2
  have hwS : G.degree w = 2 := (Finset.mem_filter.mp hvwH.2.1).2
  have huv : G.Adj u v := huvH.2.2
  have hvw : G.Adj v w := hvwH.2.2
  have huw : G.Adj u w := huwH.2.2
  -- `{u, v, w}` is closed under `G.Adj` because each of `u, v, w` has degree 2 in `G`!
  have hnb_eq : ∀ {x y z : α}, G.degree x = 2 → G.Adj x y → G.Adj x z → y ≠ z →
      ∀ t : α, G.Adj x t → t = y ∨ t = z := by
    intro x y z hdx hxy hxz hyz t hxt
    have hsub : ({y, z} : Finset α) ⊆ G.neighborFinset x := by
      intro q hq
      rcases Finset.mem_insert.mp hq with hqy | hqz
      · rw [hqy]; exact (G.mem_neighborFinset x y).mpr hxy
      · rw [Finset.mem_singleton.mp hqz]
        exact (G.mem_neighborFinset x z).mpr hxz
    have heq : ({y, z} : Finset α) = G.neighborFinset x := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [G.card_neighborFinset_eq_degree x, hdx,
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have ht : t ∈ ({y, z} : Finset α) := by
      rw [heq]; exact (G.mem_neighborFinset x t).mpr hxt
    simpa using ht
  have hclosed : ∀ x ∈ ({u, v, w} : Finset α), ∀ t : α, G.Adj x t → t ∈ ({u, v, w} : Finset α) := by
    intro x hx t hxt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rcases hnb_eq huS huv huw (G.ne_of_adj hvw) t hxt with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rcases hnb_eq hvS huv.symm hvw (G.ne_of_adj huw) t hxt with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rcases hnb_eq hwS huw.symm hvw.symm (G.ne_of_adj huv) t hxt with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hall_in : ∀ z : α, z ∈ ({u, v, w} : Finset α) := by
    intro z
    obtain ⟨p⟩ := h.preconnected u z
    have hwalk : ∀ {a b : α} (q : G.Walk a b),
        a ∈ ({u, v, w} : Finset α) → b ∈ ({u, v, w} : Finset α) := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y _ hxy r ihr => exact ihr (hclosed x ha y hxy)
    exact hwalk p (by simp)
  have hcomplete : ∀ x y : α, x ≠ y → G.Adj x y := by
    intro x y hxy
    have hx := hall_in x
    have hy := hall_in y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact huv
    · exact huw
    · exact huv.symm
    · exact False.elim (hxy rfl)
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact False.elim (hxy rfl)
  -- Every minimal total dominating set of a complete graph has cardinality `2`!
  have hcard_two : ∀ D : Finset α, IsMinimalTotalDominatingSetMirror G D → D.card = 2 := by
    intro D ⟨hDom, hMin⟩
    have hge2 : 2 ≤ D.card := by
      by_contra hlt2
      interval_cases hcd : D.card
      · have hemp : D = ∅ := Finset.card_eq_zero.mp hcd
        obtain ⟨z, hz, -⟩ := hDom u
        rw [hemp] at hz
        exact Finset.notMem_empty z hz
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcd
        obtain ⟨z, hz, hxz⟩ := hDom x
        rw [Finset.mem_singleton] at hz
        rw [hz] at hxz
        exact G.loopless.irrefl x hxz
    by_contra hne2
    have hgt2 : 2 < D.card := by omega
    obtain ⟨a, haD, b, hbD, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
    let T : Finset α := {a, b}
    have hT_sub : T ⊆ D := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact haD
      · rw [Finset.mem_singleton.mp hzb]; exact hbD
    have hT_card : T.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hT_ssub : T ⊂ D :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun hEq => by rw [← hEq, hT_card] at hgt2; omega⟩
    have hT_dom : IsTotalDominatingSetMirror G T := by
      intro z
      by_cases hza : z = a
      · rw [hza]
        exact ⟨b, by simp [T], hcomplete a b hab⟩
      · exact ⟨a, by simp [T], hcomplete z a hza⟩
    exact hMin T hT_ssub hT_dom
  intro D₁ D₂ h1 h2
  rw [hcard_two D₁ h1, hcard_two D₂ h2]

end Conjecture326

/-! ## Section 3: Reusable Finite-Graph, BFS Distance, Clique-Bipartite & Non-Traceability Toolkit -/

section Toolkit

def ofAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm.symm u v h := by rw [hsym v u]; exact h
  loopless.irrefl u h := by rw [hirr u] at h; cases h

instance instDecidableRelOfAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    DecidableRel (ofAdj adj hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (adj u v = true))

lemma degree_ofAdj_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v : Fin n) :
    (ofAdj adj hsym hirr).degree v = (Finset.univ.filter fun w => adj v w = true).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, Finset.mem_filter]
  simp [ofAdj]

lemma compl_degree_ofAdj_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v : Fin n) :
    (ofAdj adj hsym hirr)ᶜ.degree v =
      (Finset.univ.filter fun w : Fin n => v ≠ w ∧ adj v w = false).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, Finset.mem_filter, SimpleGraph.compl_adj]
  simp [ofAdj]

lemma walk_to_root_of_parent {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    ∀ v : Fin n, ∃ p : G.Walk root v, p.length ≤ depth v := by
  suffices h : ∀ k (v : Fin n), depth v ≤ k → ∃ p : G.Walk root v, p.length ≤ depth v from
    fun v => h (depth v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro v _
    by_cases hr : v = root
    · subst hr; exact ⟨Walk.nil, Nat.zero_le _⟩
    · exfalso; have := (hstep v hr).2; omega
  | succ k ih =>
    intro v hv
    by_cases hr : v = root
    · subst hr; exact ⟨Walk.nil, Nat.zero_le _⟩
    · obtain ⟨hadj, hlt⟩ := hstep v hr
      obtain ⟨p, hp⟩ := ih (parent v) (by omega)
      refine ⟨p.append (Walk.cons hadj.symm Walk.nil), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
      omega

lemma connected_of_parent {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    G.Connected := by
  have hw := walk_to_root_of_parent G root parent depth hstep
  refine Connected.mk (fun u v => ?_)
  obtain ⟨pu, -⟩ := hw u
  obtain ⟨pv, -⟩ := hw v
  exact pu.reachable.symm.trans pv.reachable

lemma multiset_sort_le_eq_of_perm {m : Multiset ℕ} {l : List ℕ}
    (hsort : l.Pairwise (· ≤ ·)) (hcoe : (↑l : Multiset ℕ) = m) :
    m.sort (· ≤ ·) = l := by
  have hperm : (m.sort (· ≤ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hcoe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (Multiset.pairwise_sort m (· ≤ ·)) hsort

/-- Any induced bipartite subgraph `s` intersects any clique `C` in at most `2` vertices. -/
lemma card_bipartite_inter_clique_le_two {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {s C : Finset α}
    (hbip : (G.induce (s : Set α)).IsBipartite)
    (hclq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    (s ∩ C).card ≤ 2 := by
  rcases hbip with ⟨col⟩
  let f : ↥(s ∩ C : Finset α) → Fin 2 := fun x =>
    col ⟨x.1, Finset.mem_coe.mpr (Finset.mem_inter.mp x.2).1⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hval_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : (G.induce (s : Set α)).Adj
        ⟨x.1, Finset.mem_coe.mpr (Finset.mem_inter.mp x.2).1⟩
        ⟨y.1, Finset.mem_coe.mpr (Finset.mem_inter.mp y.2).1⟩ :=
      hclq x.1 (Finset.mem_inter.mp x.2).2 y.1 (Finset.mem_inter.mp y.2).2 hval_ne
    exact col.valid hadj hxy
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hle
  exact hle

lemma card_filter_clique_le_one {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (A C : Finset α)
    (hind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y)
    (hclq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    (A.filter (· ∈ C)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  exact hind x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
    (hclq x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 hne)

lemma indepNeighborsCard_le_two_of_two_cliques {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (C₁ C₂ : Finset α)
    (hcov : ∀ w, G.Adj v w → w ∈ C₁ ∨ w ∈ C₂)
    (hclq1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → G.Adj x y)
    (hclq2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≠ y → G.Adj x y) :
    indepNeighborsCardMirror G v ≤ 2 := by
  classical
  unfold indepNeighborsCardMirror SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let A : Finset α := s.image Subtype.val
    have hA_card : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hs.isIndepSet (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
        (fun h => hne (congrArg Subtype.val h))
    have hA_sub : A ⊆ A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂) := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      rcases hcov x'.1 x'.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
    calc s.card = A.card := hA_card.symm
      _ ≤ (A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂)).card := Finset.card_le_card hA_sub
      _ ≤ (A.filter (· ∈ C₁)).card + (A.filter (· ∈ C₂)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add
          (card_filter_clique_le_one A C₁ hA_ind hclq1)
          (card_filter_clique_le_one A C₂ hA_ind hclq2)

lemma card_le_indepNeighborsCard_of_finset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (S : Finset α)
    (hnb : ∀ x ∈ S, G.Adj v x)
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) :
    S.card ≤ indepNeighborsCardMirror G v := by
  classical
  unfold indepNeighborsCardMirror
  let S' : Finset ↥(G.neighborSet v) := Finset.univ.filter (fun u => u.1 ∈ S)
  have hS'_card : S'.card = S.card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro x hx
      exact ⟨⟨x, hnb x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hIS : (G.induce (G.neighborSet v)).IsIndepSet (S' : Set ↥(G.neighborSet v)) := by
    intro x hx y hy hne
    have hxS : x.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyS : y.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact hind x.1 hxS y.1 hyS (fun h => hne (Subtype.ext h))
  rw [← hS'_card]
  exact hIS.card_le_indepNum

/-- Fast `List`/`Bool` BFS distance & eccentricity evaluators on `Fin n` (zero `Finset` quotient
reductions inside `decide`). -/
def bfsLayerBool {n : ℕ} (adj : Fin n → Fin n → Bool) (cur : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun w => cur.any (fun v => (v == w) || adj v w)

lemma mem_bfsLayerBool {n : ℕ} (adj : Fin n → Fin n → Bool) (cur : List (Fin n)) (w : Fin n) :
    w ∈ bfsLayerBool adj cur ↔ w ∈ cur ∨ ∃ v ∈ cur, adj v w = true := by
  simp only [bfsLayerBool, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, hv, hvw | hadj⟩
    · subst hvw; exact Or.inl hv
    · exact Or.inr ⟨v, hv, hadj⟩
  · rintro (hw | ⟨v, hv, hadj⟩)
    · exact ⟨w, hw, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr hadj⟩

lemma reachable_of_mem_iterate_bfsLayerBool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    {m : ℕ} {u v : Fin n} (hv : v ∈ (bfsLayerBool adj)^[m] [u]) :
    (ofAdj adj hsym hirr).Reachable u v := by
  induction m generalizing v with
  | zero =>
    rw [Function.iterate_zero_apply, List.mem_singleton] at hv
    exact hv ▸ Reachable.refl _
  | succ m ih =>
    rw [Function.iterate_succ_apply', mem_bfsLayerBool] at hv
    rcases hv with hv | ⟨w, hw, hwv⟩
    · exact ih hv
    · exact (ih hw).trans (Adj.reachable hwv)

def fastDistAux {n : ℕ} (adj : Fin n → Fin n → Bool) (target : Fin n) :
    ℕ → ℕ → List (Fin n) → ℕ
  | 0, _, _ => 0
  | fuel + 1, depth, reached =>
    if reached.elem target then depth
    else fastDistAux adj target fuel (depth + 1) (bfsLayerBool adj reached)

def fastDist {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℕ :=
  if u == v then 0
  else fastDistAux adj v n 1 (bfsLayerBool adj [u])

private lemma mem_iterate_bfsLayerBool_dist_le {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (u w : Fin n) (m : ℕ) (hw : w ∈ (bfsLayerBool adj)^[m] [u]) :
    (ofAdj adj hsym hirr).dist u w ≤ m := by
  set G := ofAdj adj hsym hirr
  induction m generalizing w with
  | zero =>
    rw [Function.iterate_zero_apply, List.mem_singleton] at hw
    subst hw; simp
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp, mem_bfsLayerBool] at hw
    rcases hw with hw | ⟨a, ha_mem, hadj⟩
    · exact Nat.le_succ_of_le (ih w hw)
    · have hadjG : G.Adj a w := hadj
      by_cases ha : a = u
      · subst ha
        exact le_trans (dist_le (.cons hadjG .nil)) (by simp [Walk.length_cons])
      · by_cases hd : G.dist u a = 0
        · rw [dist_eq_zero_iff_eq_or_not_reachable] at hd
          rcases hd with rfl | hd
          · exact absurd rfl ha
          · have : ¬G.Reachable u w := fun hr =>
              hd (hr.elim (fun p => (p.append (.cons hadjG.symm .nil)).reachable))
            rw [dist_eq_zero_of_not_reachable this]; omega
        · obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero hd
          have ha_dist := ih a ha_mem
          exact le_trans (dist_le (p.append (.cons hadjG .nil)))
            (by simp [Walk.length_append, Walk.length_cons, Walk.length_nil, hp]; omega)

private lemma dist_le_mem_iterate_bfsLayerBool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (u w : Fin n) (m : ℕ) (hdist : (ofAdj adj hsym hirr).dist u w ≤ m)
    (hreach : w = u ∨ (ofAdj adj hsym hirr).Reachable u w) :
    w ∈ (bfsLayerBool adj)^[m] [u] := by
  set G := ofAdj adj hsym hirr
  induction m generalizing w with
  | zero =>
    rcases hreach with rfl | hr
    · simp
    · have h0 := Nat.le_zero.mp hdist
      rw [dist_eq_zero_iff_eq_or_not_reachable] at h0
      rcases h0 with rfl | h0
      · simp
      · exact absurd hr h0
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp, mem_bfsLayerBool]
    by_cases hle : G.dist u w ≤ m
    · left; exact ih w hle hreach
    · right
      obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist u w ≠ 0)
      have hlen : p.length = m + 1 := by omega
      refine ⟨p.getVert m, ?_, ?_⟩
      · exact ih _ (le_trans (dist_le (p.take m))
          (by rw [Walk.take_length]; omega)) (Or.inr (p.take m).reachable)
      · have hadjG := p.adj_getVert_succ (show m < p.length from by omega)
        rw [show m + 1 = p.length from by omega, p.getVert_length] at hadjG
        exact hadjG

lemma dist_ofAdj_eq_fastDist {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (u v : Fin n) :
    (ofAdj adj hsym hirr).dist u v = fastDist adj u v := by
  set G := ofAdj adj hsym hirr
  unfold fastDist
  by_cases huv : u = v
  · subst huv; simp
  · have hbeq : (u == v) = false := beq_false_of_ne huv
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    symm
    suffices hsuff : ∀ (fuel depth : ℕ) (reached : List (Fin n)),
        (∀ w, w ∈ reached ↔ w ∈ (bfsLayerBool adj)^[depth] [u]) →
        (∀ d, d < depth → v ∉ (bfsLayerBool adj)^[d] [u]) →
        fuel + depth ≥ n + 1 →
        fastDistAux adj v fuel depth reached = G.dist u v by
      exact hsuff n 1 (bfsLayerBool adj [u])
        (fun _ => Iff.rfl)
        (fun d hd => by
          have := Nat.lt_of_lt_of_le hd (Nat.le_refl 1)
          interval_cases d; simp [Ne.symm huv])
        (by omega)
    intro fuel
    induction fuel with
    | zero =>
      intro depth _ _ h_not_found h_fuel
      simp only [fastDistAux]
      symm; rw [dist_eq_zero_iff_eq_or_not_reachable]
      right; intro hr
      obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
      have hlt : G.dist u v < depth := by
        calc G.dist u v = p.length := hp_len.symm
          _ < Fintype.card (Fin n) := hp_path.length_lt
          _ = n := Fintype.card_fin n
          _ < depth := by omega
      exact h_not_found (G.dist u v) hlt
        (dist_le_mem_iterate_bfsLayerBool adj hsym hirr u v _ le_rfl (Or.inr hr))
    | succ fuel ih =>
      intro depth reached h_inv h_not_found h_fuel
      simp only [fastDistAux]
      by_cases helem : reached.elem v = true
      · simp only [helem, ↓reduceIte]
        have hv : v ∈ reached := List.mem_of_elem_eq_true helem
        have hle : G.dist u v ≤ depth :=
          mem_iterate_bfsLayerBool_dist_le adj hsym hirr u v depth ((h_inv v).mp hv)
        by_contra hne
        have hlt : G.dist u v < depth := by omega
        have hreach : G.Reachable u v :=
          reachable_of_mem_iterate_bfsLayerBool adj hsym hirr ((h_inv v).mp hv)
        exact h_not_found (G.dist u v) hlt
          (dist_le_mem_iterate_bfsLayerBool adj hsym hirr u v _ le_rfl (Or.inr hreach))
      · have hfalse : reached.elem v = false := Bool.eq_false_iff.mpr helem
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hv_not : v ∉ reached := fun hm => helem (List.elem_eq_true_of_mem hm)
        have h_inv' : ∀ w, w ∈ bfsLayerBool adj reached ↔
            w ∈ (bfsLayerBool adj)^[depth + 1] [u] := by
          intro w
          rw [mem_bfsLayerBool, Function.iterate_succ', Function.comp, mem_bfsLayerBool]
          simp only [h_inv]
        exact ih (depth + 1) (bfsLayerBool adj reached) h_inv'
          (fun d hd => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
            · exact h_not_found d hd
            · rwa [← h_inv])
          (by omega)

private lemma foldl_max_props : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl max a ∧
    (∀ x ∈ l, x ≤ l.foldl max a) ∧
    (l.foldl max a = a ∨ ∃ x ∈ l, l.foldl max a = x)
  | [], a => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
  | b :: rest, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max_props rest (max a b)
    refine ⟨le_trans (le_max_left a b) h1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_trans (le_max_right a x) h1
      · exact h2 x hxr
    · rcases h3 with heq | ⟨x, hxr, hxeq⟩
      · by_cases hab : a ≤ b
        · exact Or.inr ⟨b, List.mem_cons_self, heq.trans (max_eq_right hab)⟩
        · exact Or.inl (heq.trans (max_eq_left (le_of_not_ge hab)))
      · exact Or.inr ⟨x, List.mem_cons_of_mem b hxr, hxeq⟩

def fastEccent {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  ((List.finRange n).map (fastDist adj u)).foldl max 0

def fastEdiam {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ :=
  ((List.finRange n).map (fastEccent adj)).foldl max 0

lemma eccent_ofAdj_eq_fastEccent {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (hc : (ofAdj adj hsym hirr).Connected) (u : Fin n) :
    (ofAdj adj hsym hirr).eccent u = (fastEccent adj u : ℕ∞) := by
  set G := ofAdj adj hsym hirr
  obtain ⟨_, hle_all, h_att⟩ := foldl_max_props ((List.finRange n).map (fastDist adj u)) 0
  apply le_antisymm
  · rw [eccent_le_iff]; intro v
    rw [← (hc.preconnected u v).coe_dist_eq_edist, dist_ofAdj_eq_fastDist]
    have hmem : fastDist adj u v ∈ (List.finRange n).map (fastDist adj u) :=
      List.mem_map_of_mem (List.mem_finRange v)
    exact_mod_cast hle_all _ hmem
  · rcases h_att with h0 | ⟨x, hx, heq⟩
    · change (fastEccent adj u : ℕ∞) ≤ G.eccent u
      rw [show fastEccent adj u = 0 from h0]
      simp
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      change (fastEccent adj u : ℕ∞) ≤ G.eccent u
      rw [show fastEccent adj u = fastDist adj u v from heq,
        ← dist_ofAdj_eq_fastDist adj hsym hirr u v,
        (hc.preconnected u v).coe_dist_eq_edist]
      exact edist_le_eccent

lemma ediam_ofAdj_eq_fastEdiam {n : ℕ} [NeZero n] (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (hc : (ofAdj adj hsym hirr).Connected) :
    (ofAdj adj hsym hirr).ediam = (fastEdiam adj : ℕ∞) := by
  set G := ofAdj adj hsym hirr
  obtain ⟨_, hle_all, h_att⟩ := foldl_max_props ((List.finRange n).map (fastEccent adj)) 0
  apply le_antisymm
  · rw [ediam_le_iff]; intro u v
    have hecc := eccent_ofAdj_eq_fastEccent adj hsym hirr hc u
    have hmem : fastEccent adj u ∈ (List.finRange n).map (fastEccent adj) :=
      List.mem_map_of_mem (List.mem_finRange u)
    calc G.edist u v ≤ G.eccent u := edist_le_eccent
      _ = (fastEccent adj u : ℕ∞) := hecc
      _ ≤ (fastEdiam adj : ℕ∞) := by exact_mod_cast hle_all _ hmem
  · rcases h_att with h0 | ⟨x, hx, heq⟩
    · change (fastEdiam adj : ℕ∞) ≤ G.ediam
      rw [show fastEdiam adj = 0 from h0]
      simp
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      change (fastEdiam adj : ℕ∞) ≤ G.ediam
      rw [show fastEdiam adj = fastEccent adj u from heq,
        ← eccent_ofAdj_eq_fastEccent adj hsym hirr hc u]
      exact eccent_le_ediam

lemma pos_dist_iff_of_connected {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (u v : V) :
    0 < G.dist u v ↔ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, dist_eq_zero_iff_eq_or_not_reachable]
  simp [hc u v]

lemma card_product_univ_filter_ne {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    ((B ×ˢ (Finset.univ : Finset α)).filter (fun p : α × α => p.1 ≠ p.2)).card =
      B.card * (Fintype.card α - 1) := by
  let diag : Finset (α × α) := B.image (fun u => (u, u))
  have hsub : diag ⊆ B ×ˢ (Finset.univ : Finset α) := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hu, Finset.mem_univ u⟩
  have hflt : (B ×ˢ (Finset.univ : Finset α)).filter (fun p : α × α => p.1 ≠ p.2) =
      (B ×ˢ (Finset.univ : Finset α)) \ diag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_univ, and_true,
      diag, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hne⟩
      exact ⟨hu, fun ⟨w, _, hw1, hw2⟩ => hne (hw1.symm.trans hw2)⟩
    · rintro ⟨hu, hnd⟩
      exact ⟨hu, fun heq => hnd ⟨u, hu, rfl, heq⟩⟩
  have hdiag_card : diag.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => (Prod.mk.inj h).1)
  have heq := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hflt, hdiag_card, Finset.card_product, Finset.card_univ] at heq
  by_cases h0 : Fintype.card α = 0
  · have hB0 : B.card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_univ B)
    rw [h0, hB0] at heq ⊢
    omega
  · have hmul : B.card * (Fintype.card α - 1) + B.card = B.card * Fintype.card α := by
      cases hc : Fintype.card α with
      | zero => exact False.elim (h0 hc)
      | succ m => simp [Nat.mul_succ]
    omega

lemma sum_fin_eq_map_finRange {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ u : Fin n, f u) = ((List.finRange n).map f).sum := by
  have huniv : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext u; simp
  rw [huniv, List.sum_toFinset _ (List.nodup_finRange n)]

lemma sup_fin_eq_foldl_max {n : ℕ} (f : Fin n → ℕ) :
    (Finset.univ.sup f) = ((List.finRange n).map f).foldl max 0 := by
  obtain ⟨_, hle_all, h_att⟩ := foldl_max_props ((List.finRange n).map f) 0
  apply le_antisymm
  · apply Finset.sup_le
    intro u _
    exact hle_all (f u) (List.mem_map_of_mem (List.mem_finRange u))
  · rcases h_att with h0 | ⟨x, hx, heq⟩
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      rw [heq]
      exact Finset.le_sup (Finset.mem_univ u)

private lemma walk_support_adj_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ) (hk : k + 1 < p.support.length),
      G.Adj (p.support.get ⟨k, by omega⟩) (p.support.get ⟨k + 1, hk⟩)
  | _, _, .nil, k, hk => by simp at hk
  | _, _, @Walk.cons _ _ _ _ _ hxy q, 0, _ => by
    cases q with
    | nil => simpa [Walk.support_cons] using hxy
    | cons _ _ => simpa [Walk.support_cons] using hxy
  | _, _, @Walk.cons _ _ _ _ _ _ q, k + 1, hk => by
    have hk' : k + 1 < q.support.length := by simpa [Walk.support_cons] using hk
    simpa [Walk.support_cons] using walk_support_adj_succ q k hk'

/-- Every Hamiltonian walk on `Fin n` yields a bijection `f : Fin n → Fin n` stepping along
`G.Adj`. -/
lemma exists_bijective_chain_of_hamiltonian {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b : Fin n} (p : G.Walk a b) (hp : p.IsHamiltonian) :
    ∃ f : Fin n → Fin n, Function.Bijective f ∧
      ∀ k : ℕ, (hk : k + 1 < n) → G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) := by
  have hnd : p.support.Nodup := hp.isPath.support_nodup
  have huniv : p.support.toFinset = Finset.univ := by
    ext v; simp [hp.mem_support v]
  have hlen : p.support.length = n := by
    have hc := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let f : Fin n → Fin n := fun i => p.support.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (hp.mem_support v)
    exact ⟨⟨idx.val, by have h := idx.isLt; omega⟩, hidx⟩
  refine ⟨f, Finite.surjective_iff_bijective.mp hsurj, ?_⟩
  intro k hk
  exact walk_support_adj_succ p k (by rw [hlen]; exact hk)

end Toolkit

/-! ## Section 4: Theorem 2 — Conjecture 21 (`10`-Vertex `K_4 ⊔ K_3 ⊔ 3` Counterexample) -/

section Conjecture21

def edges21 : List (Fin 10 × Fin 10) :=
  [(0,4),(0,7),(0,9),(1,5),(1,8),(2,6),(2,8),(3,7),(4,7),(4,9),(5,8),(6,9),(7,9)]

def adj21 (u v : Fin 10) : Bool :=
  edges21.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G21 : SimpleGraph (Fin 10) := ofAdj adj21 (by decide) (by decide)

def parent21 : Fin 10 → Fin 10
  | 0 => 0 | 4 => 0 | 7 => 0 | 9 => 0
  | 3 => 7 | 6 => 9 | 2 => 6 | 8 => 2 | 1 => 8 | _ => 8

def depth21 : Fin 10 → ℕ
  | 0 => 0
  | 4 => 1 | 7 => 1 | 9 => 1
  | 3 => 2 | 6 => 2
  | 2 => 3
  | 8 => 4
  | _ => 5

lemma G21_connected : G21.Connected :=
  connected_of_parent G21 0 parent21 depth21 (by decide)

lemma G21_bipartite_le : largestInducedBipartiteMirror G21 ≤ 7 := by
  unfold largestInducedBipartiteMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun _ => 0) (fun {x _} _ =>
      False.elim (Finset.notMem_empty x.1 (Finset.mem_coe.mp x.2)))⟩
  · rintro n ⟨s, hbip, rfl⟩
    let C₁ : Finset (Fin 10) := {0, 4, 7, 9}
    let C₂ : Finset (Fin 10) := {1, 5, 8}
    let R : Finset (Fin 10) := {2, 3, 6}
    have h1 : (s ∩ C₁).card ≤ 2 := card_bipartite_inter_clique_le_two hbip (by decide)
    have h2 : (s ∩ C₂).card ≤ 2 := card_bipartite_inter_clique_le_two hbip (by decide)
    have h3 : (s ∩ R).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
    have hcov : s ⊆ (s ∩ C₁) ∪ (s ∩ C₂) ∪ (s ∩ R) := by
      intro v hv
      have huniv : v ∈ C₁ ∪ C₂ ∪ R := by
        have : C₁ ∪ C₂ ∪ R = Finset.univ := by decide
        rw [this]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp huniv with h12 | hR
      · rcases Finset.mem_union.mp h12 with hC1 | hC2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hC1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hC2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hR⟩)
    calc s.card
        ≤ ((s ∩ C₁) ∪ (s ∩ C₂) ∪ (s ∩ R)).card := Finset.card_le_card hcov
      _ ≤ ((s ∩ C₁) ∪ (s ∩ C₂)).card + (s ∩ R).card := Finset.card_union_le _ _
      _ ≤ (s ∩ C₁).card + (s ∩ C₂).card + (s ∩ R).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + 2 + 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3

open scoped Classical in
theorem conjecture21_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ maxEccentricityVerticesMirror G
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * avgB⌉ ≤ (largestInducedBipartiteMirror G : ℤ) := by
  intro hAll
  have h10 := hAll (Fin 10) G21 G21_connected
  dsimp only at h10
  let B21 : Finset (Fin 10) := {1, 3, 5}
  have hB_eq : (Finset.univ.filter fun v : Fin 10 => v ∈ maxEccentricityVerticesMirror G21) =
      B21 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVerticesMirror,
      Set.mem_ofPred_eq, eccent_ofAdj_eq_fastEccent adj21 (by decide) (by decide) G21_connected,
      ediam_ofAdj_eq_fastEdiam adj21 (by decide) (by decide) G21_connected, Nat.cast_inj, B21]
    revert v; decide
  rw [hB_eq] at h10
  let PBc : Finset (Fin 10 × Fin 10) :=
    (B21 ×ˢ Finset.univ).filter (fun p : Fin 10 × Fin 10 => p.1 ≠ p.2)
  have hPB_eq : ((B21 ×ˢ Finset.univ).filter
      fun p : Fin 10 × Fin 10 => 0 < G21.dist p.1 p.2) = PBc := by
    ext ⟨u, v⟩
    simp only [PBc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      pos_dist_iff_of_connected G21_connected]
  rw [hPB_eq] at h10
  have hPB_card : PBc.card = 27 := by
    dsimp only [PBc]
    rw [Finset.filter_congr_decidable, card_product_univ_filter_ne, Fintype.card_fin]
    have hBc : B21.card = 3 := by decide
    rw [hBc]
  have hPB_sum : (∑ p ∈ PBc, (G21.dist p.1 p.2 : ℝ)) = 95 := by
    have hfull : (∑ p ∈ PBc, (G21.dist p.1 p.2 : ℝ)) =
        ((∑ u ∈ B21, ∑ v : Fin 10, G21.dist u v : ℕ) : ℝ) := by
      push_cast
      rw [← Finset.sum_product']
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      rintro ⟨u, v⟩ huv hnot
      simp only [PBc, Finset.mem_filter] at hnot
      have heq : u = v := Classical.not_not.mp (fun hne => hnot ⟨huv, hne⟩)
      subst heq; simp
    have hnat : (∑ u ∈ B21, ∑ v : Fin 10, G21.dist u v) = 95 := by
      have heq : (∑ u ∈ B21, ∑ v : Fin 10, G21.dist u v) =
          (([1, 3, 5] : List (Fin 10)).map
            (fun u => ((List.finRange 10).map (fastDist adj21 u)).sum)).sum := by
        have hB : B21 = ([1, 3, 5] : List (Fin 10)).toFinset := by decide
        rw [hB, List.sum_toFinset _ (by decide)]
        congr 1
        refine List.map_congr_left (fun u _ => ?_)
        rw [sum_fin_eq_map_finRange]
        congr 1
        exact List.map_congr_left
          (fun v _ => dist_ofAdj_eq_fastDist adj21 (by decide) (by decide) u v)
      rw [heq]; decide
    rw [hfull, hnat]; norm_num
  rw [hPB_sum, hPB_card] at h10
  push_cast at h10
  have hceil : (8 : ℤ) ≤ ⌈(2 : ℝ) * ((95 : ℝ) / (27 : ℝ))⌉ := by
    rw [Int.le_ceil_iff]
    norm_num
  have hb7 : (largestInducedBipartiteMirror G21 : ℤ) ≤ 7 := by exact_mod_cast G21_bipartite_le
  omega

end Conjecture21

/-! ## Section 5: Theorem 3 — Conjecture 22 (New `15`-Vertex Periphery-Distance Counterexample) -/

section Conjecture22

def nb22 : Fin 15 → List (Fin 15)
  | 0 => [2, 3, 4, 5, 6, 7, 8]
  | 1 => [9, 10, 11]
  | 2 => [0, 3, 4, 5, 6, 7, 8, 12]
  | 3 => [0, 2, 4, 5, 6, 7, 8, 13]
  | 4 => [0, 2, 3, 5, 6, 7, 8, 14]
  | 5 => [0, 2, 3, 4, 6, 7, 8]
  | 6 => [0, 2, 3, 4, 5, 7, 8]
  | 7 => [0, 2, 3, 4, 5, 6, 8]
  | 8 => [0, 2, 3, 4, 5, 6, 7]
  | 9 => [1, 12]
  | 10 => [1, 13]
  | 11 => [1, 14]
  | 12 => [2, 9]
  | 13 => [3, 10]
  | _ => [4, 11]

def adj22 (u v : Fin 15) : Bool :=
  (nb22 u).elem v

lemma adj22_symm : ∀ u v : Fin 15, adj22 u v = adj22 v u := by decide
lemma adj22_irrefl : ∀ u : Fin 15, adj22 u u = false := by decide

abbrev G22 : SimpleGraph (Fin 15) := ofAdj adj22 adj22_symm adj22_irrefl

def parent22 : Fin 15 → Fin 15
  | 0 => 0
  | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0
  | 12 => 2 | 13 => 3 | 14 => 4
  | 9 => 12 | 10 => 13 | 11 => 14
  | _ => 9

def depth22 : Fin 15 → ℕ
  | 0 => 0
  | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1
  | 12 => 2 | 13 => 2 | 14 => 2
  | 9 => 3 | 10 => 3 | 11 => 3
  | _ => 4

lemma G22_connected : G22.Connected :=
  connected_of_parent G22 0 parent22 depth22 (by decide)

def ecc22 : Fin 15 → ℕ
  | 0 => 4 | 1 => 4 | 5 => 4 | 6 => 4 | 7 => 4 | 8 => 4
  | _ => 3

def sum22 : Fin 15 → ℕ
  | 0 => 26 | 1 => 38
  | 2 => 23 | 3 => 23 | 4 => 23
  | 5 => 26 | 6 => 26 | 7 => 26 | 8 => 26
  | 9 => 35 | 10 => 35 | 11 => 35
  | _ => 30

def rowOk22 (u : Fin 15) : Bool :=
  (fastEccent adj22 u == ecc22 u) &&
  (((List.finRange 15).map (fastDist adj22 u)).sum == sum22 u)

private lemma rowOk22_g0 : ([0, 1, 2] : List (Fin 15)).all rowOk22 = true := by decide
private lemma rowOk22_g1 : ([3, 4, 5] : List (Fin 15)).all rowOk22 = true := by decide
private lemma rowOk22_g2 : ([6, 7, 8] : List (Fin 15)).all rowOk22 = true := by decide
private lemma rowOk22_g3 : ([9, 10, 11] : List (Fin 15)).all rowOk22 = true := by decide
private lemma rowOk22_g4 : ([12, 13, 14] : List (Fin 15)).all rowOk22 = true := by decide

private lemma rowOk22_all (u : Fin 15) : rowOk22 u = true := by
  have hmem : u ∈ ([0, 1, 2] : List (Fin 15)) ∨ u ∈ ([3, 4, 5] : List (Fin 15)) ∨
      u ∈ ([6, 7, 8] : List (Fin 15)) ∨ u ∈ ([9, 10, 11] : List (Fin 15)) ∨
      u ∈ ([12, 13, 14] : List (Fin 15)) := by
    revert u; decide
  rcases hmem with h | h | h | h | h
  · exact List.all_eq_true.mp rowOk22_g0 u h
  · exact List.all_eq_true.mp rowOk22_g1 u h
  · exact List.all_eq_true.mp rowOk22_g2 u h
  · exact List.all_eq_true.mp rowOk22_g3 u h
  · exact List.all_eq_true.mp rowOk22_g4 u h

lemma fastEccent22_eq (u : Fin 15) : fastEccent adj22 u = ecc22 u := by
  have h := rowOk22_all u
  unfold rowOk22 at h
  rw [Bool.and_eq_true] at h
  exact eq_of_beq h.1

lemma fastRowSum22_eq (u : Fin 15) :
    ((List.finRange 15).map (fastDist adj22 u)).sum = sum22 u := by
  have h := rowOk22_all u
  unfold rowOk22 at h
  rw [Bool.and_eq_true] at h
  exact eq_of_beq h.2

lemma fastEdiam22_eq : fastEdiam adj22 = 4 := by
  unfold fastEdiam
  have hmap : (List.finRange 15).map (fastEccent adj22) = (List.finRange 15).map ecc22 :=
    List.map_congr_left (fun u _ => fastEccent22_eq u)
  rw [hmap]; decide

def B22Set : Finset (Fin 15) := ([0, 1, 5, 6, 7, 8] : List (Fin 15)).toFinset

private lemma G22_B22_card : B22Set.card = 6 := by
  dsimp [B22Set]
  rw [List.toFinset_card_of_nodup (by decide)]
  rfl

open scoped Classical in
private lemma G22_B_eq :
    (Finset.univ.filter fun v : Fin 15 => v ∈ maxEccentricityVerticesMirror G22) = B22Set := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVerticesMirror,
    Set.mem_ofPred_eq, eccent_ofAdj_eq_fastEccent adj22 adj22_symm adj22_irrefl G22_connected,
    ediam_ofAdj_eq_fastEdiam adj22 adj22_symm adj22_irrefl G22_connected, Nat.cast_inj,
    fastEccent22_eq, fastEdiam22_eq, B22Set, List.mem_toFinset]
  revert v; decide

private lemma G22_PB_sum_nat : (∑ u ∈ B22Set, ∑ v : Fin 15, G22.dist u v) = 168 := by
  have heq : (∑ u ∈ B22Set, ∑ v : Fin 15, G22.dist u v) =
      (([0, 1, 5, 6, 7, 8] : List (Fin 15)).map sum22).sum := by
    dsimp [B22Set]
    rw [List.sum_toFinset _ (by decide)]
    congr 1
    refine List.map_congr_left (fun u _ => ?_)
    rw [sum_fin_eq_map_finRange, ← fastRowSum22_eq u]
    congr 1
    exact List.map_congr_left
      (fun v _ => dist_ofAdj_eq_fastDist adj22 adj22_symm adj22_irrefl u v)
  exact heq.trans (by decide)

private lemma G22_tot_dist_nat : (∑ u : Fin 15, ∑ v : Fin 15, G22.dist u v) = 432 := by
  have heq : (∑ u : Fin 15, ∑ v : Fin 15, G22.dist u v) =
      (((List.finRange 15).map sum22).sum) := by
    rw [sum_fin_eq_map_finRange]
    congr 1
    refine List.map_congr_left (fun u _ => ?_)
    rw [sum_fin_eq_map_finRange, ← fastRowSum22_eq u]
    congr 1
    exact List.map_congr_left
      (fun v _ => dist_ofAdj_eq_fastDist adj22 adj22_symm adj22_irrefl u v)
  exact heq.trans (by decide)

private lemma G22_avgDistance : averageDistanceMirror G22 = 432 / 210 := by
  unfold averageDistanceMirror
  rw [Fintype.card_fin]
  simp only [show (15 > 1) by omega, ↓reduceIte]
  have htot : (∑ u : Fin 15, ∑ v : Fin 15, (G22.dist u v : ℝ)) = 432 := by
    exact_mod_cast G22_tot_dist_nat
  rw [htot]
  norm_num

open scoped Classical in
theorem conjecture22_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ maxEccentricityVerticesMirror G
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * averageDistanceMirror G⌉ ≤ ⌈2 * avgB⌉ := by
  intro hAll
  have h15 := hAll (Fin 15) G22 G22_connected
  dsimp only at h15
  rw [G22_B_eq] at h15
  let PBc : Finset (Fin 15 × Fin 15) :=
    (B22Set ×ˢ Finset.univ).filter (fun p : Fin 15 × Fin 15 => p.1 ≠ p.2)
  have hPB_eq : ((B22Set ×ˢ Finset.univ).filter
      fun p : Fin 15 × Fin 15 => 0 < G22.dist p.1 p.2) = PBc := by
    ext ⟨u, v⟩
    simp only [PBc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      pos_dist_iff_of_connected G22_connected]
  rw [hPB_eq] at h15
  have hPB_card : PBc.card = 84 := by
    dsimp only [PBc]
    rw [Finset.filter_congr_decidable, card_product_univ_filter_ne, G22_B22_card, Fintype.card_fin]
  have hPB_sum : (∑ p ∈ PBc, (G22.dist p.1 p.2 : ℝ)) = 168 := by
    have hfull : (∑ p ∈ PBc, (G22.dist p.1 p.2 : ℝ)) =
        ((∑ u ∈ B22Set, ∑ v : Fin 15, G22.dist u v : ℕ) : ℝ) := by
      push_cast
      rw [← Finset.sum_product']
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      rintro ⟨u, v⟩ huv hnot
      simp only [PBc, Finset.mem_filter] at hnot
      have heq : u = v := Classical.not_not.mp (fun hne => hnot ⟨huv, hne⟩)
      subst heq; simp
    rw [hfull, G22_PB_sum_nat]; norm_num
  rw [hPB_sum, hPB_card, G22_avgDistance] at h15
  push_cast at h15
  have hlhs : (5 : ℤ) ≤ ⌈(2 : ℝ) * ((432 : ℝ) / (210 : ℝ))⌉ := by
    rw [Int.le_ceil_iff]; norm_num
  have hrhs : ⌈(2 : ℝ) * ((168 : ℝ) / (84 : ℝ))⌉ ≤ (4 : ℤ) := by
    rw [Int.ceil_le]; norm_num
  omega

end Conjecture22

/-! ## Section 6: Theorem 4 — Conjecture 26 (Reduced `123`-Vertex `K_{82} ⊔ K_{41}` Witness) -/

section Conjecture26

/-- Two-clique graph on `Fin 123`: `A = [0, 82)` (`K_{82}`), `B = [82, 123)` (`K_{41}`),
with `a_i ~ b_{82 + j} ↔ i < j`. -/
def G26 : SimpleGraph (Fin 123) where
  Adj u v := u ≠ v ∧
    ((u.val < 82 ∧ v.val < 82) ∨
     (82 ≤ u.val ∧ 82 ≤ v.val) ∨
     (u.val < 82 ∧ 82 ≤ v.val ∧ u.val + 82 < v.val) ∨
     (82 ≤ u.val ∧ v.val < 82 ∧ v.val + 82 < u.val))
  symm.symm u v h := by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
  loopless.irrefl u h := h.1 rfl

instance : DecidableRel G26.Adj := fun u v => by
  unfold G26; dsimp only; infer_instance

lemma G26_connected : G26.Connected := by
  let a0 : Fin 123 := ⟨0, by omega⟩
  let b40 : Fin 123 := ⟨122, by omega⟩
  have ha0_b40 : G26.Adj a0 b40 := by
    refine ⟨by decide, Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))⟩
  have hreach : ∀ v : Fin 123, G26.Reachable a0 v := by
    intro v
    by_cases hv : v.val < 82
    · by_cases hv0 : v = a0
      · subst hv0; exact Reachable.refl _
      · exact Adj.reachable ⟨ Ne.symm hv0, Or.inl ⟨by dsimp [a0]; omega, hv⟩⟩
    · by_cases hvb : v = b40
      · subst hvb; exact ha0_b40.reachable
      · exact ha0_b40.reachable.trans
          (Adj.reachable ⟨Ne.symm hvb, Or.inr (Or.inl ⟨by dsimp [b40]; omega, by omega⟩)⟩)
  exact Connected.mk (fun u v => (hreach u).symm.trans (hreach v))

lemma G26_bipartite_le : largestInducedBipartiteMirror G26 ≤ 4 := by
  unfold largestInducedBipartiteMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun _ => 0) (fun {x _} _ =>
      False.elim (Finset.notMem_empty x.1 (Finset.mem_coe.mp x.2)))⟩
  · rintro n ⟨s, hbip, rfl⟩
    let CA : Finset (Fin 123) := Finset.univ.filter fun u : Fin 123 => u.val < 82
    let CB : Finset (Fin 123) := Finset.univ.filter fun u : Fin 123 => 82 ≤ u.val
    have hA : (s ∩ CA).card ≤ 2 := by
      refine card_bipartite_inter_clique_le_two hbip ?_
      intro x hx y hy hxy
      exact ⟨hxy, Or.inl ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩⟩
    have hB : (s ∩ CB).card ≤ 2 := by
      refine card_bipartite_inter_clique_le_two hbip ?_
      intro x hx y hy hxy
      exact ⟨hxy, Or.inr (Or.inl ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩)⟩
    have hcov : s ⊆ (s ∩ CA) ∪ (s ∩ CB) := by
      intro v hv
      by_cases hlt : v.val < 82
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
    calc s.card
        ≤ ((s ∩ CA) ∪ (s ∩ CB)).card := Finset.card_le_card hcov
      _ ≤ (s ∩ CA).card + (s ∩ CB).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add hA hB

lemma G26_degree_formula (u : Fin 123) :
    G26.degree u =
      if u.val < 40 then 121 - u.val
      else if u.val < 82 then 81
      else u.val - 42 := by
  rw [← G26.card_neighborFinset_eq_degree]
  let f : Fin 123 → ℕ := Fin.val
  have hinj : Function.Injective f := Fin.val_injective
  rw [← Finset.card_image_of_injective (G26.neighborFinset u) hinj]
  by_cases hu40 : u.val < 40
  · simp only [hu40, ↓reduceIte]
    have himg : (G26.neighborFinset u).image f =
        ((Finset.Ico 0 82).erase u.val) ∪ Finset.Ico (u.val + 83) 123 := by
      ext m
      simp only [f, Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        Finset.mem_erase, Finset.mem_Ico]
      constructor
      · rintro ⟨w, ⟨hne, hcases⟩, rfl⟩
        have hw_ne : w.val ≠ u.val := fun h => hne (Fin.ext h.symm)
        rcases hcases with ⟨_, hw82⟩ | ⟨hu82, _⟩ | ⟨_, _, hlt⟩ | ⟨hu82, _, _⟩
        · exact Or.inl ⟨hw_ne, Nat.zero_le _, hw82⟩
        · omega
        · exact Or.inr ⟨by omega, w.isLt⟩
        · omega
      · rintro (⟨hne, _, hm82⟩ | ⟨hlo, hhi⟩)
        · refine ⟨⟨m, by omega⟩, ⟨fun h => hne (congrArg Fin.val h).symm, Or.inl ⟨by omega, hm82⟩⟩, rfl⟩
        · refine ⟨⟨m, hhi⟩, ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega, by dsimp; omega⟩))⟩, rfl⟩
    rw [himg, Finset.card_union_of_disjoint]
    · rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩),
        Nat.card_Ico, Nat.card_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (Finset.mem_Ico.mp (Finset.mem_erase.mp hm1).2).2
      have h2 := (Finset.mem_Ico.mp hm2).1
      omega
  · by_cases hu82 : u.val < 82
    · simp only [hu40, hu82, ↓reduceIte]
      have himg : (G26.neighborFinset u).image f = (Finset.Ico 0 82).erase u.val := by
        ext m
        simp only [f, Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
          Finset.mem_Ico]
        constructor
        · rintro ⟨w, ⟨hne, hcases⟩, rfl⟩
          have hw_ne : w.val ≠ u.val := fun h => hne (Fin.ext h.symm)
          rcases hcases with ⟨_, hw82⟩ | ⟨h82, _⟩ | ⟨_, _, hlt⟩ | ⟨h82, _, _⟩
          · exact ⟨hw_ne, Nat.zero_le _, hw82⟩
          · omega
          · have := w.isLt; omega
          · omega
        · rintro ⟨hne, _, hm82⟩
          exact ⟨⟨m, by omega⟩, ⟨fun h => hne (congrArg Fin.val h).symm, Or.inl ⟨hu82, hm82⟩⟩, rfl⟩
      rw [himg, Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hu82⟩), Nat.card_Ico]
    · simp only [hu40, hu82, ↓reduceIte]
      have himg : (G26.neighborFinset u).image f =
          Finset.Ico 0 (u.val - 82) ∪ ((Finset.Ico 82 123).erase u.val) := by
        ext m
        simp only [f, Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_union,
          Finset.mem_erase, Finset.mem_Ico]
        constructor
        · rintro ⟨w, ⟨hne, hcases⟩, rfl⟩
          have hw_ne : w.val ≠ u.val := fun h => hne (Fin.ext h.symm)
          rcases hcases with ⟨h1, _⟩ | ⟨_, hw82⟩ | ⟨h1, _, _⟩ | ⟨_, hw82, hlt⟩
          · omega
          · exact Or.inr ⟨hw_ne, hw82, w.isLt⟩
          · omega
          · exact Or.inl ⟨Nat.zero_le _, by omega⟩
        · rintro (⟨_, hhi⟩ | ⟨hne, hlo, hhi⟩)
          · refine ⟨⟨m, by have := u.isLt; omega⟩,
              ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; have := u.isLt; omega,
                  by dsimp; omega⟩))⟩, rfl⟩
          · refine ⟨⟨m, hhi⟩, ⟨fun h => hne (congrArg Fin.val h).symm,
              Or.inr (Or.inl ⟨by omega, hlo⟩)⟩, rfl⟩
      rw [himg, Finset.card_union_of_disjoint]
      · rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩),
          Nat.card_Ico, Nat.card_Ico]
        have := u.isLt
        omega
      · rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := (Finset.mem_Ico.mp hm1).2
        have h2 := (Finset.mem_Ico.mp (Finset.mem_erase.mp hm2).2).1
        have := u.isLt
        omega

lemma G26_distinct_degrees :
    (Finset.univ.image fun v : Fin 123 => G26.degree v) = Finset.Icc 40 121 := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, G26_degree_formula]
  constructor
  · rintro ⟨u, rfl⟩
    have := u.isLt
    split_ifs <;> omega
  · rintro ⟨hlo, hhi⟩
    by_cases hd80 : d ≤ 80
    · refine ⟨⟨d + 42, by omega⟩, ?_⟩
      simp only []
      split_ifs <;> omega
    · by_cases hd81 : d = 81
      · subst hd81
        refine ⟨⟨40, by omega⟩, ?_⟩
        simp only []
        split_ifs <;> omega
      · refine ⟨⟨121 - d, by omega⟩, ?_⟩
        simp only []
        split_ifs <;> omega

open scoped Classical in
theorem conjecture26_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (largestInducedBipartiteMirror G : ℤ) := by
  intro hAll
  have h123 := hAll (Fin 123) G26 G26_connected
  rw [G26_distinct_degrees, Nat.card_Icc] at h123
  have hcard82 : (121 + 1 - 40 : ℕ) = 82 := rfl
  rw [hcard82] at h123
  push_cast at h123
  have hpow : (3 : ℝ) < (82 : ℝ) ^ (1 / 4 : ℝ) := by
    have h81 : (3 : ℝ) = ((3 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h81]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hceil : (5 : ℤ) ≤ ⌈1 + (82 : ℝ) ^ (1 / 4 : ℝ)⌉ := by
    rw [Int.le_ceil_iff]
    push_cast
    linarith
  have hb4 : (largestInducedBipartiteMirror G26 : ℤ) ≤ 4 := by exact_mod_cast G26_bipartite_le
  omega

end Conjecture26

/-! ## Section 7: Theorem 5 — Conjecture 28 (`8`-Vertex Two-`K_4` Counterexample) -/

section Conjecture28

def edges28 : List (Fin 8 × Fin 8) :=
  [(0,2),(0,4),(0,6),(0,7),(1,3),(1,5),(1,6),(1,7),(2,4),(2,6),(2,7),(3,5),(3,6),(3,7),(4,6),(5,7)]

def adj28 (u v : Fin 8) : Bool :=
  edges28.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G28 : SimpleGraph (Fin 8) := ofAdj adj28 (by decide) (by decide)

def parent28 : Fin 8 → Fin 8
  | 0 => 0
  | 2 => 0 | 4 => 0 | 6 => 0 | 7 => 0
  | 5 => 7
  | _ => 6

def depth28 : Fin 8 → ℕ
  | 0 => 0
  | 2 => 1 | 4 => 1 | 6 => 1 | 7 => 1
  | _ => 2

lemma G28_connected : G28.Connected :=
  connected_of_parent G28 0 parent28 depth28 (by decide)

lemma G28_bipartite_le : largestInducedBipartiteMirror G28 ≤ 4 := by
  unfold largestInducedBipartiteMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun _ => 0) (fun {x _} _ =>
      False.elim (Finset.notMem_empty x.1 (Finset.mem_coe.mp x.2)))⟩
  · rintro n ⟨s, hbip, rfl⟩
    let C₁ : Finset (Fin 8) := {0, 2, 4, 6}
    let C₂ : Finset (Fin 8) := {1, 3, 5, 7}
    have h1 : (s ∩ C₁).card ≤ 2 := card_bipartite_inter_clique_le_two hbip (by decide)
    have h2 : (s ∩ C₂).card ≤ 2 := card_bipartite_inter_clique_le_two hbip (by decide)
    have hcov : s ⊆ (s ∩ C₁) ∪ (s ∩ C₂) := by
      intro v hv
      have : v ∈ C₁ ∪ C₂ := by
        have hEq : C₁ ∪ C₂ = Finset.univ := by decide
        rw [hEq]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp this with hC1 | hC2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hC1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hC2⟩)
    calc s.card
        ≤ ((s ∩ C₁) ∪ (s ∩ C₂)).card := Finset.card_le_card hcov
      _ ≤ (s ∩ C₁).card + (s ∩ C₂).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add h1 h2

lemma G28_minDegree : G28.minDegree = 3 := by
  apply le_antisymm
  · have h4 : G28.degree 4 = 3 := by rw [degree_ofAdj_eq]; decide
    rw [← h4]
    exact G28.minDegree_le_degree 4
  · refine G28.le_minDegree_of_forall_le_degree 3 (fun v => ?_)
    rw [degree_ofAdj_eq]
    revert v; decide

lemma G28_maxDegree : G28.maxDegree = 5 := by
  apply le_antisymm
  · refine G28.maxDegree_le_of_forall_degree_le 5 (fun v => ?_)
    rw [degree_ofAdj_eq]
    revert v; decide
  · have h6 : G28.degree 6 = 5 := by rw [degree_ofAdj_eq]; decide
    rw [← h6]
    exact G28.degree_le_maxDegree 6

open scoped Classical in
theorem conjecture28_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ bMirror G := by
  intro hAll
  have h8 := hAll (Fin 8) G28 G28_connected
  dsimp only at h8
  have hA_eq : (Finset.univ.filter fun v : Fin 8 => G28.degree v = G28.minDegree) =
      ({4, 5} : Finset (Fin 8)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G28_minDegree, degree_ofAdj_eq]
    revert v; decide
  have hM_eq : (Finset.univ.filter fun v : Fin 8 => G28.degree v = G28.maxDegree) =
      ({6, 7} : Finset (Fin 8)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G28_maxDegree, degree_ofAdj_eq]
    revert v; decide
  rw [hA_eq, hM_eq] at h8
  set dAnat : ℕ := sInf {d : ℕ | ∃ u ∈ ({4, 5} : Finset (Fin 8)),
    ∃ v ∈ ({4, 5} : Finset (Fin 8)), u ≠ v ∧ G28.dist u v = d}
  set dMnat : ℕ := sInf {d : ℕ | ∃ u ∈ ({6, 7} : Finset (Fin 8)),
    ∃ v ∈ ({6, 7} : Finset (Fin 8)), u ≠ v ∧ G28.dist u v = d}
  change (dAnat : ℝ) + (dMnat : ℝ) ^ (1 / 4 : ℝ) ≤ bMirror G28 at h8
  have hdA : 3 ≤ dAnat := by
    apply le_csInf
    · exact ⟨G28.dist 4 5, 4, by decide, 5, by decide, by decide, rfl⟩
    · rintro d ⟨u, hu, v, hv, huv, rfl⟩
      rw [dist_ofAdj_eq_fastDist]
      revert huv hv v hu u; decide
  have hdM : 2 ≤ dMnat := by
    apply le_csInf
    · exact ⟨G28.dist 6 7, 6, by decide, 7, by decide, by decide, rfl⟩
    · rintro d ⟨u, hu, v, hv, huv, rfl⟩
      rw [dist_ofAdj_eq_fastDist]
      revert huv hv v hu u; decide
  have hb : bMirror G28 ≤ 4 := by
    unfold bMirror
    exact Nat.cast_le.mpr G28_bipartite_le
  have hdA_r : (3 : ℝ) ≤ (dAnat : ℝ) := Nat.cast_le.mpr hdA
  have hdM_r : (1 : ℝ) < (dMnat : ℝ) ^ (1 / 4 : ℝ) := by
    have hge2 : (2 : ℝ) ≤ (dMnat : ℝ) := Nat.cast_le.mpr hdM
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (dMnat : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hge2 (by norm_num)
  linarith

end Conjecture28

/-! ## Section 8: Theorem 6 — Conjecture 128 (`6`-Vertex Minimum-Order Double-Star Counterexample) -/

section Conjecture128

def edges128 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,4),(0,5),(1,2),(1,3)]

def adj128 (u v : Fin 6) : Bool :=
  edges128.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G128 : SimpleGraph (Fin 6) := ofAdj adj128 (by decide) (by decide)

def parent128 : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 0 | 4 => 0 | 5 => 0
  | _ => 1

def depth128 : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1 | 4 => 1 | 5 => 1
  | _ => 2

lemma G128_connected : G128.Connected :=
  connected_of_parent G128 0 parent128 depth128 (by decide)

def deg128 : Fin 6 → ℕ
  | 0 => 3 | 1 => 3 | _ => 1

lemma G128_degree_eq (v : Fin 6) : G128.degree v = deg128 v := by
  rw [degree_ofAdj_eq]; revert v; decide

lemma G128_degreeSequence : degreeSequenceMirror G128 = [1, 1, 1, 1, 3, 3] := by
  unfold degreeSequenceMirror
  have hmap : (Finset.univ.val.map fun v : Fin 6 => G128.degree v) =
      (Finset.univ.val.map deg128) := by
    congr 1; funext v; exact G128_degree_eq v
  rw [hmap]
  apply multiset_sort_le_eq_of_perm (by decide)
  have huniv : (Finset.univ : Finset (Fin 6)).val =
      ↑([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
    have hfin : (Finset.univ : Finset (Fin 6)) =
        ([0, 1, 2, 3, 4, 5] : List (Fin 6)).toFinset := by decide
    rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (by decide)]
  rw [huniv, Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr (by decide)

/-- Every edge of `G128` touches `0` or `1`, so any matching has at most `2` edges. -/
lemma G128_matchingNumber_le : matchingNumberMirror G128 ≤ 2 := by
  classical
  unfold matchingNumberMirror
  apply csSup_le
  · exact ⟨0, ⊥, fun _ hv => False.elim hv, by simp⟩
  · rintro r ⟨M, hM, rfl⟩
    have hcov : ∀ u v : Fin 6, G128.Adj u v → (0 : Fin 6) ∈ s(u, v) ∨ (1 : Fin 6) ∈ s(u, v) := by
      decide
    let pickHub : Sym2 (Fin 6) → Fin 2 := fun e => if (0 : Fin 6) ∈ e then 0 else 1
    have hmem_hub : ∀ e ∈ M.edgeSet.toFinset,
        ((if (0 : Fin 6) ∈ e then (0 : Fin 6) else 1) ∈ e) := by
      intro e he
      rw [Set.mem_toFinset] at he
      have heG := M.edgeSet_subset he
      induction e using Sym2.ind with
      | h u v =>
        rcases hcov u v heG with h0 | h1
        · simp [h0]
        · by_cases h0 : (0 : Fin 6) ∈ s(u, v)
          · simp [h0]
          · simp [h0, h1]
    have hinj : Set.InjOn pickHub (M.edgeSet.toFinset : Set (Sym2 (Fin 6))) := by
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      let z : Fin 6 := if (0 : Fin 6) ∈ e₁ then 0 else 1
      have hsame : (if (0 : Fin 6) ∈ e₂ then (0 : Fin 6) else 1) = z := by
        dsimp [pickHub, z] at heq ⊢
        split_ifs at heq ⊢ <;> first | rfl | cases heq
      have hh1 : z ∈ e₁ := hmem_hub e₁ (Finset.mem_coe.mp he₁)
      have hh2 : z ∈ e₂ := by
        have := hmem_hub e₂ (Finset.mem_coe.mp he₂)
        rwa [hsame] at this
      obtain ⟨y₁, hy₁⟩ := Sym2.mem_iff_exists.mp hh1
      obtain ⟨y₂, hy₂⟩ := Sym2.mem_iff_exists.mp hh2
      have hm1 : M.Adj z y₁ := by
        have h := Set.mem_toFinset.mp (Finset.mem_coe.mp he₁)
        rw [hy₁, Subgraph.mem_edgeSet] at h
        exact h
      have hm2 : M.Adj z y₂ := by
        have h := Set.mem_toFinset.mp (Finset.mem_coe.mp he₂)
        rw [hy₂, Subgraph.mem_edgeSet] at h
        exact h
      have hy_eq : y₁ = y₂ := hM.eq_of_adj_left hm1 hm2
      exact hne (hy₁.trans (hy_eq ▸ hy₂.symm))
    have hcard : M.edgeSet.toFinset.card ≤ (Finset.univ : Finset (Fin 2)).card := by
      calc M.edgeSet.toFinset.card
          = (M.edgeSet.toFinset.image pickHub).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
    rw [Finset.card_fin] at hcard
    change (M.edgeSet.toFinset.card : ℝ) ≤ 2
    exact_mod_cast hcard

theorem conjecture128_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequenceMirror G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        matchingNumberMirror G := by
  intro hAll
  let X : Finset (Fin 6) := {0, 2, 3}
  have h6 := hAll (Fin 6) G128 X G128_connected (by decide) (by decide) (by decide)
  dsimp only at h6
  rw [G128_degreeSequence] at h6
  have hf1 : (Finset.univ.filter fun v : Fin 6 => G128.degree v = 1).card = 4 := by
    have : (Finset.univ.filter fun v : Fin 6 => G128.degree v = 1) =
        (Finset.univ.filter fun v : Fin 6 => deg128 v = 1) := by
      ext v; simp [G128_degree_eq]
    rw [this]; decide
  have hsup : (Xᶜ.sup fun v : Fin 6 => G128.degree v) = 3 := by
    have : (Xᶜ.sup fun v : Fin 6 => G128.degree v) = (Xᶜ.sup deg128) :=
      Finset.sup_congr rfl (fun v _ => G128_degree_eq v)
    rw [this]; decide
  have hd0 : ([1, 1, 1, 1, 3, 3] : List ℕ).getD 0 0 = 1 := rfl
  have hd1 : ([1, 1, 1, 1, 3, 3] : List ℕ).getD 1 0 = 1 := rfl
  rw [hd0, hd1, hf1, hsup] at h6
  have hmin3 : min (min 4 4) 3 = 3 := rfl
  rw [hmin3] at h6
  push_cast at h6
  have hmu2 := G128_matchingNumber_le
  linarith

end Conjecture128

/-! ## Section 9: Theorems 7 & 8 — Conjectures 193 & 202 (Shared `18`-Vertex Two-Lobe Witness) -/

section Conjectures193And202

def nb18 : Fin 18 → List (Fin 18)
  | 0 => [1, 7, 16] | 1 => [0, 2, 7] | 2 => [1, 3] | 3 => [2, 4, 5]
  | 4 => [3, 5, 17] | 5 => [3, 4, 6] | 6 => [5, 7] | 7 => [0, 1, 6]
  | 8 => [9, 15, 16] | 9 => [8, 10, 15] | 10 => [9, 11] | 11 => [10, 12, 13]
  | 12 => [11, 13, 17] | 13 => [11, 12, 14] | 14 => [13, 15] | 15 => [8, 9, 14]
  | 16 => [0, 8] | _ => [4, 12]

def adj18 (u v : Fin 18) : Bool :=
  (nb18 u).elem v

lemma adj18_symm : ∀ u v : Fin 18, adj18 u v = adj18 v u := by decide
lemma adj18_irrefl : ∀ u : Fin 18, adj18 u u = false := by decide

abbrev G18 : SimpleGraph (Fin 18) := ofAdj adj18 adj18_symm adj18_irrefl

def parent18 : Fin 18 → Fin 18
  | 0 => 0
  | 1 => 0 | 7 => 0 | 16 => 0
  | 2 => 1 | 6 => 7 | 8 => 16
  | 3 => 2 | 5 => 6 | 9 => 8 | 15 => 8
  | 4 => 3 | 10 => 9 | 14 => 15
  | 17 => 4 | 11 => 10 | 13 => 14
  | _ => 11

def depth18 : Fin 18 → ℕ
  | 0 => 0
  | 1 => 1 | 7 => 1 | 16 => 1
  | 2 => 2 | 6 => 2 | 8 => 2
  | 3 => 3 | 5 => 3 | 9 => 3 | 15 => 3
  | 4 => 4 | 10 => 4 | 14 => 4
  | 17 => 5 | 11 => 5 | 13 => 5
  | _ => 6

lemma G18_connected : G18.Connected :=
  connected_of_parent G18 0 parent18 depth18 (by decide)

def clqA18 : Fin 18 → Finset (Fin 18)
  | 0 => {1, 7} | 1 => {0, 7} | 2 => {1} | 3 => {4, 5}
  | 4 => {3, 5} | 5 => {3, 4} | 6 => {5} | 7 => {0, 1}
  | 8 => {9, 15} | 9 => {8, 15} | 10 => {9} | 11 => {12, 13}
  | 12 => {11, 13} | 13 => {11, 12} | 14 => {13} | 15 => {8, 9}
  | 16 => {0} | _ => {4}

def clqB18 : Fin 18 → Finset (Fin 18)
  | 0 => {16} | 1 => {2} | 2 => {3} | 3 => {2}
  | 4 => {17} | 5 => {6} | 6 => {7} | 7 => {6}
  | 8 => {16} | 9 => {10} | 10 => {11} | 11 => {10}
  | 12 => {17} | 13 => {14} | 14 => {15} | 15 => {14}
  | 16 => {8} | _ => {12}

def pair18 : Fin 18 → Finset (Fin 18)
  | 0 => {1, 16} | 1 => {0, 2} | 2 => {1, 3} | 3 => {2, 4}
  | 4 => {3, 17} | 5 => {4, 6} | 6 => {5, 7} | 7 => {0, 6}
  | 8 => {9, 16} | 9 => {8, 10} | 10 => {9, 11} | 11 => {10, 12}
  | 12 => {11, 17} | 13 => {12, 14} | 14 => {13, 15} | 15 => {8, 14}
  | 16 => {0, 8} | _ => {4, 12}

lemma G18_indepNeighbors_eq_two (v : Fin 18) : indepNeighborsCardMirror G18 v = 2 := by
  apply le_antisymm
  · refine indepNeighborsCard_le_two_of_two_cliques G18 v (clqA18 v) (clqB18 v) ?_ ?_ ?_
    · revert v; decide
    · revert v; decide
    · revert v; decide
  · have hcard : (pair18 v).card = 2 := by revert v; decide
    have hnb : ∀ x ∈ pair18 v, G18.Adj v x := by revert v; decide
    have hind : ∀ x ∈ pair18 v, ∀ y ∈ pair18 v, x ≠ y → ¬ G18.Adj x y := by revert v; decide
    rw [← hcard]
    exact card_le_indepNeighborsCard_of_finset G18 v (pair18 v) hnb hind

def complDeg18 : Fin 18 → ℕ
  | 2 => 15 | 6 => 15 | 10 => 15 | 14 => 15 | 16 => 15 | 17 => 15
  | _ => 14

lemma G18_compl_degree_eq [inst : DecidableRel G18ᶜ.Adj] (v : Fin 18) :
    G18ᶜ.degree v = complDeg18 v := by
  rw [← G18ᶜ.card_neighborFinset_eq_degree]
  have hnb : G18ᶜ.neighborFinset v =
      Finset.univ.filter (fun w : Fin 18 => (v != w) && !adj18 v w) := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, ofAdj, bne_iff_ne]
  rw [hnb]
  clear hnb
  revert v; decide

lemma G18_compl_degreeSequence [inst : DecidableRel G18ᶜ.Adj] :
    degreeSequenceMirror G18ᶜ =
      [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15] := by
  unfold degreeSequenceMirror
  have hmap : (Finset.univ.val.map fun v : Fin 18 => G18ᶜ.degree v) =
      (Finset.univ.val.map complDeg18) := by
    congr 1; funext v; exact G18_compl_degree_eq v
  rw [hmap]
  apply multiset_sort_le_eq_of_perm (by decide)
  have huniv : (Finset.univ : Finset (Fin 18)).val =
      ↑(List.finRange 18) := by
    have hfin : (Finset.univ : Finset (Fin 18)) = (List.finRange 18).toFinset := by decide
    rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange 18)]
  rw [huniv, Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr (by decide)

private lemma sum_bool_flips_mod_two (g : ℕ → Bool) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, if g k != g (k + 1) then 1 else 0) % 2 =
      if g 0 != g m then 1 else 0
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, sum_bool_flips_mod_two g m]
    cases g 0 <;> cases g m <;> cases g (m + 1) <;> simp

/-- If a lobe `S_lobe` (`L = {0..7}` or `R = {8..15}`) contains neither endpoint `f 0` nor `f 17`,
degree-`2` triangle saturation prevents any step of `f` from leaving `S_lobe`. -/
private lemma G18_no_lobe_without_endpoints
    (f : Fin 18 → Fin 18) (hbij : Function.Bijective f)
    (hadj : ∀ k : ℕ, (hk : k + 1 < 18) → G18.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩))
    (off : ℕ) (hoff : off = 0 ∨ off = 8)
    (hno_end : ∀ v : Fin 18, off ≤ v.val ∧ v.val < off + 8 → v ≠ f 0 ∧ v ≠ f ⟨17, by omega⟩) :
    False := by
  classical
  let pos : Fin 18 → Fin 18 := Function.surjInv hbij.2
  have hfpos : ∀ v : Fin 18, f (pos v) = v := Function.surjInv_eq hbij.2
  have hposf : ∀ i : Fin 18, pos (f i) = i := fun i => hbij.1 (hfpos (f i))
  let PathAdj : Fin 18 → Fin 18 → Prop := fun u w =>
    (pos u).val + 1 = (pos w).val ∨ (pos w).val + 1 = (pos u).val
  have hPA_symm : ∀ u w, PathAdj u w → PathAdj w u := fun _ _ h => h.symm
  have hPA_adj : ∀ u w, PathAdj u w → G18.Adj u w := by
    intro u w h
    rcases h with h1 | h2
    · have hk : (pos u).val + 1 < 18 := by rw [h1]; exact (pos w).isLt
      have ha := hadj (pos u).val hk
      have heq1 : (⟨(pos u).val, by omega⟩ : Fin 18) = pos u := Fin.ext rfl
      have heq2 : (⟨(pos u).val + 1, hk⟩ : Fin 18) = pos w := Fin.ext h1
      rwa [heq1, heq2, hfpos u, hfpos w] at ha
    · have hk : (pos w).val + 1 < 18 := by rw [h2]; exact (pos u).isLt
      have ha := hadj (pos w).val hk
      have heq1 : (⟨(pos w).val, by omega⟩ : Fin 18) = pos w := Fin.ext rfl
      have heq2 : (⟨(pos w).val + 1, hk⟩ : Fin 18) = pos u := Fin.ext h2
      rw [heq1, heq2, hfpos w, hfpos u] at ha
      exact ha.symm
  -- No vertex can be `PathAdj` to 3 distinct vertices (`|pos w - pos u| = 1` has `≤ 2` solutions).
  have hPA_no_three : ∀ u w₁ w₂ w₃ : Fin 18,
      w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      PathAdj u w₁ → PathAdj u w₂ → PathAdj u w₃ → False := by
    intro u w₁ w₂ w₃ h12 h13 h23 p1 p2 p3
    have hp12 : (pos w₁).val ≠ (pos w₂).val := fun h => h12 (by
      rw [← hfpos w₁, ← hfpos w₂, Fin.ext h])
    have hp13 : (pos w₁).val ≠ (pos w₃).val := fun h => h13 (by
      rw [← hfpos w₁, ← hfpos w₃, Fin.ext h])
    have hp23 : (pos w₂).val ≠ (pos w₃).val := fun h => h23 (by
      rw [← hfpos w₂, ← hfpos w₃, Fin.ext h])
    dsimp [PathAdj] at p1 p2 p3
    omega
  -- Every interior vertex `v` (`v ≠ f 0`, `v ≠ f 17`) has two distinct `PathAdj` neighbors!
  have hPA_two : ∀ v : Fin 18, v ≠ f 0 → v ≠ f ⟨17, by omega⟩ →
      ∃ w₁ w₂ : Fin 18, w₁ ≠ w₂ ∧ PathAdj v w₁ ∧ PathAdj v w₂ := by
    intro v hv0 hv17
    have hp0 : (pos v).val ≠ 0 := fun h => hv0 (by rw [← hfpos v]; congr 1; exact Fin.ext h)
    have hp17 : (pos v).val ≠ 17 := fun h => hv17 (by rw [← hfpos v]; congr 1; exact Fin.ext h)
    have hlt18 := (pos v).isLt
    let i₁ : Fin 18 := ⟨(pos v).val - 1, by omega⟩
    let i₂ : Fin 18 := ⟨(pos v).val + 1, by omega⟩
    refine ⟨f i₁, f i₂, fun h => ?_, ?_, ?_⟩
    · have := congrArg Fin.val (hbij.1 h)
      dsimp [i₁, i₂] at this; omega
    · dsimp [PathAdj]; rw [hposf i₁]; dsimp [i₁]; omega
    · dsimp [PathAdj]; rw [hposf i₂]; dsimp [i₂]; omega
  let mkV : ℕ → Fin 18 := fun j => ⟨(off + j) % 18, Nat.mod_lt _ (by omega)⟩
  have hmem_lobe : ∀ j < 8, off ≤ (mkV j).val ∧ (mkV j).val < off + 8 := by
    intro j hj; dsimp [mkV]; rcases hoff with rfl | rfl <;> omega
  let v0 := mkV 0; let v1 := mkV 1; let v2 := mkV 2; let v3 := mkV 3
  let v4 := mkV 4; let v5 := mkV 5; let v6 := mkV 6; let v7 := mkV 7
  let br0 : Fin 18 := ⟨16, by omega⟩
  let br4 : Fin 18 := ⟨17, by omega⟩
  -- Exact neighborhoods in `G18` for `off ∈ {0, 8}`:
  have hnb2 : ∀ w, G18.Adj v2 w → w = v1 ∨ w = v3 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb6 : ∀ w, G18.Adj v6 w → w = v5 ∨ w = v7 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb1 : ∀ w, G18.Adj v1 w → w = v2 ∨ w = v0 ∨ w = v7 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb7 : ∀ w, G18.Adj v7 w → w = v6 ∨ w = v0 ∨ w = v1 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb0 : ∀ w, G18.Adj v0 w → w = v1 ∨ w = v7 ∨ w = br0 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb3 : ∀ w, G18.Adj v3 w → w = v2 ∨ w = v4 ∨ w = v5 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb5 : ∀ w, G18.Adj v5 w → w = v6 ∨ w = v4 ∨ w = v3 := by
    rcases hoff with rfl | rfl <;> decide
  have hnb4 : ∀ w, G18.Adj v4 w → w = v3 ∨ w = v5 ∨ w = br4 := by
    rcases hoff with rfl | rfl <;> decide
  have hdist : v0 ≠ v1 ∧ v0 ≠ v7 ∧ v1 ≠ v2 ∧ v1 ≠ v7 ∧ v2 ≠ v3 ∧
      v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 ∧ v5 ≠ v6 ∧ v6 ≠ v7 ∧
      v0 ≠ br0 ∧ v1 ≠ br0 ∧ v7 ≠ br0 ∧ v4 ≠ br4 ∧ v3 ≠ br4 ∧ v5 ≠ br4 := by
    rcases hoff with rfl | rfl <;> decide
  -- `v2` forces `PathAdj v2 v1` and `PathAdj v2 v3`
  have ⟨p21, p23⟩ : PathAdj v2 v1 ∧ PathAdj v2 v3 := by
    obtain ⟨e1, e2⟩ := hno_end v2 (hmem_lobe 2 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v2 e1 e2
    rcases hnb2 w₁ (hPA_adj v2 w₁ pw1) with rfl | rfl <;>
      rcases hnb2 w₂ (hPA_adj v2 w₂ pw2) with rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨pw1, pw2⟩
    · exact ⟨pw2, pw1⟩
    · exact False.elim (hne rfl)
  -- `v6` forces `PathAdj v6 v5` and `PathAdj v6 v7`
  have ⟨p65, p67⟩ : PathAdj v6 v5 ∧ PathAdj v6 v7 := by
    obtain ⟨e1, e2⟩ := hno_end v6 (hmem_lobe 6 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v6 e1 e2
    rcases hnb6 w₁ (hPA_adj v6 w₁ pw1) with rfl | rfl <;>
      rcases hnb6 w₂ (hPA_adj v6 w₂ pw2) with rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨pw1, pw2⟩
    · exact ⟨pw2, pw1⟩
    · exact False.elim (hne rfl)
  -- `¬ PathAdj v1 v7` (else `v0` cannot have 2 `PathAdj` neighbors!)
  have hnot17 : ¬ PathAdj v1 v7 := by
    intro p17
    have hn01 : ¬ PathAdj v0 v1 := fun p01 =>
      hPA_no_three v1 v2 v7 v0 (by rcases hoff with rfl | rfl <;> decide)
        (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
        (hPA_symm _ _ p21) p17 (hPA_symm _ _ p01)
    have hn07 : ¬ PathAdj v0 v7 := fun p07 =>
      hPA_no_three v7 v6 v1 v0 (by rcases hoff with rfl | rfl <;> decide)
        (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
        (hPA_symm _ _ p67) (hPA_symm _ _ p17) (hPA_symm _ _ p07)
    obtain ⟨e1, e2⟩ := hno_end v0 (hmem_lobe 0 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v0 e1 e2
    have hw1 : w₁ = br0 := by
      rcases hnb0 w₁ (hPA_adj v0 w₁ pw1) with rfl | rfl | rfl
      · exact False.elim (hn01 pw1)
      · exact False.elim (hn07 pw1)
      · rfl
    have hw2 : w₂ = br0 := by
      rcases hnb0 w₂ (hPA_adj v0 w₂ pw2) with rfl | rfl | rfl
      · exact False.elim (hn01 pw2)
      · exact False.elim (hn07 pw2)
      · rfl
    exact hne (hw1.trans hw2.symm)
  -- Therefore `PathAdj v1 v0` and `PathAdj v7 v0`, saturating `v0` so `¬ PathAdj v0 br0`!
  have p10 : PathAdj v1 v0 := by
    obtain ⟨e1, e2⟩ := hno_end v1 (hmem_lobe 1 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v1 e1 e2
    rcases hnb1 w₁ (hPA_adj v1 w₁ pw1) with rfl | rfl | rfl
    · rcases hnb1 w₂ (hPA_adj v1 w₂ pw2) with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact pw2
      · exact False.elim (hnot17 pw2)
    · exact pw1
    · exact False.elim (hnot17 pw1)
  have p70 : PathAdj v7 v0 := by
    obtain ⟨e1, e2⟩ := hno_end v7 (hmem_lobe 7 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v7 e1 e2
    rcases hnb7 w₁ (hPA_adj v7 w₁ pw1) with rfl | rfl | rfl
    · rcases hnb7 w₂ (hPA_adj v7 w₂ pw2) with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact pw2
      · exact False.elim (hnot17 (hPA_symm _ _ pw2))
    · exact pw1
    · exact False.elim (hnot17 (hPA_symm _ _ pw1))
  have hnot0_br : ¬ PathAdj v0 br0 := fun p0b =>
    hPA_no_three v0 v1 v7 br0 (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
      (hPA_symm _ _ p10) (hPA_symm _ _ p70) p0b
  -- Symmetrically `¬ PathAdj v3 v5`, forcing `PathAdj v3 v4` & `PathAdj v5 v4`, so `¬ PathAdj v4 br4`!
  have hnot35 : ¬ PathAdj v3 v5 := by
    intro p35
    have hn43 : ¬ PathAdj v4 v3 := fun p43 =>
      hPA_no_three v3 v2 v5 v4 (by rcases hoff with rfl | rfl <;> decide)
        (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
        (hPA_symm _ _ p23) p35 (hPA_symm _ _ p43)
    have hn45 : ¬ PathAdj v4 v5 := fun p45 =>
      hPA_no_three v5 v6 v3 v4 (by rcases hoff with rfl | rfl <;> decide)
        (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
        (hPA_symm _ _ p65) (hPA_symm _ _ p35) (hPA_symm _ _ p45)
    obtain ⟨e1, e2⟩ := hno_end v4 (hmem_lobe 4 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v4 e1 e2
    have hw1 : w₁ = br4 := by
      rcases hnb4 w₁ (hPA_adj v4 w₁ pw1) with rfl | rfl | rfl
      · exact False.elim (hn43 pw1)
      · exact False.elim (hn45 pw1)
      · rfl
    have hw2 : w₂ = br4 := by
      rcases hnb4 w₂ (hPA_adj v4 w₂ pw2) with rfl | rfl | rfl
      · exact False.elim (hn43 pw2)
      · exact False.elim (hn45 pw2)
      · rfl
    exact hne (hw1.trans hw2.symm)
  have p34 : PathAdj v3 v4 := by
    obtain ⟨e1, e2⟩ := hno_end v3 (hmem_lobe 3 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v3 e1 e2
    rcases hnb3 w₁ (hPA_adj v3 w₁ pw1) with rfl | rfl | rfl
    · rcases hnb3 w₂ (hPA_adj v3 w₂ pw2) with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact pw2
      · exact False.elim (hnot35 pw2)
    · exact pw1
    · exact False.elim (hnot35 pw1)
  have p54 : PathAdj v5 v4 := by
    obtain ⟨e1, e2⟩ := hno_end v5 (hmem_lobe 5 (by omega))
    obtain ⟨w₁, w₂, hne, pw1, pw2⟩ := hPA_two v5 e1 e2
    rcases hnb5 w₁ (hPA_adj v5 w₁ pw1) with rfl | rfl | rfl
    · rcases hnb5 w₂ (hPA_adj v5 w₂ pw2) with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact pw2
      · exact False.elim (hnot35 (hPA_symm _ _ pw2))
    · exact pw1
    · exact False.elim (hnot35 (hPA_symm _ _ pw1))
  have hnot4_br : ¬ PathAdj v4 br4 := fun p4b =>
    hPA_no_three v4 v3 v5 br4 (by rcases hoff with rfl | rfl <;> decide)
      (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
      (hPA_symm _ _ p34) (hPA_symm _ _ p54) p4b
  -- Every `G18` edge crossing out of `[off, off + 8)` is `(v0, br0)` or `(v4, br4)`!
  have honly_bridges : ∀ x y : Fin 18,
      (off ≤ x.val ∧ x.val < off + 8) → ¬ (off ≤ y.val ∧ y.val < off + 8) →
      G18.Adj x y → (x = v0 ∧ y = br0) ∨ (x = v4 ∧ y = br4) := by
    rcases hoff with rfl | rfl <;> decide
  have hstep_closed : ∀ k : ℕ, (hk : k + 1 < 18) →
      ((off ≤ (f ⟨k, by omega⟩).val ∧ (f ⟨k, by omega⟩).val < off + 8) ↔
       (off ≤ (f ⟨k + 1, hk⟩).val ∧ (f ⟨k + 1, hk⟩).val < off + 8)) := by
    intro k hk
    have ha := hadj k hk
    have hpa : PathAdj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) := by
      dsimp [PathAdj]; rw [hposf ⟨k, by omega⟩, hposf ⟨k + 1, hk⟩]; left; rfl
    constructor
    · intro hxk
      by_contra hyk
      rcases honly_bridges _ _ hxk hyk ha with ⟨hx0, hyb⟩ | ⟨hx4, hyb⟩
      · exact hnot0_br (hx0 ▸ hyb ▸ hpa)
      · exact hnot4_br (hx4 ▸ hyb ▸ hpa)
    · intro hyk
      by_contra hxk
      rcases honly_bridges _ _ hyk hxk ha.symm with ⟨hy0, hxb⟩ | ⟨hy4, hxb⟩
      · exact hnot0_br (hy0 ▸ hxb ▸ hPA_symm _ _ hpa)
      · exact hnot4_br (hy4 ▸ hxb ▸ hPA_symm _ _ hpa)
  have hall_same : ∀ k : ℕ, (hk : k < 18) →
      ((off ≤ (f ⟨k, hk⟩).val ∧ (f ⟨k, hk⟩).val < off + 8) ↔
       (off ≤ (f 0).val ∧ (f 0).val < off + 8)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (hstep_closed k hk).symm.trans (ih (by omega))
  have hin := (hall_same (pos v0).val (pos v0).isLt).mp (by
    rw [hfpos v0]; exact hmem_lobe 0 (by omega))
  have hout := (hall_same (pos br0).val (pos br0).isLt).mpr hin
  rw [hfpos br0] at hout
  dsimp [br0] at hout
  rcases hoff with rfl | rfl <;> omega

private lemma G18_cross_edges :
    ∀ x y : Fin 18, G18.Adj x y →
      (decide (8 ≤ x.val ∧ x.val < 16) != decide (8 ≤ y.val ∧ y.val < 16)) = true →
      (x = 16 ∧ y = 8) ∨ (x = 8 ∧ y = 16) ∨ (x = 17 ∧ y = 12) ∨ (x = 12 ∧ y = 17) := by
  decide

private lemma G18_exists_bridge_step
    (f : Fin 18 → Fin 18) (hbij : Function.Bijective f)
    (hadj : ∀ k : ℕ, (hk : k + 1 < 18) → G18.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩))
    (pos : Fin 18 → Fin 18) (hfpos : ∀ v : Fin 18, f (pos v) = v)
    (hposf : ∀ i : Fin 18, pos (f i) = i)
    (br tgt oth : Fin 18)
    (hpos_gt : 0 < (pos br).val) (hpos_lt : (pos br).val < 17)
    (hnb_br : ∀ w : Fin 18, G18.Adj br w → w = oth ∨ w = tgt) (hoth_ne : oth ≠ tgt) :
    ∃ k₀ : ℕ, k₀ ∈ Finset.range 17 ∧
      ∀ k ∈ Finset.range 17,
        (if hk : k + 1 < 18 then
          (f ⟨k, by omega⟩ = br ∧ f ⟨k + 1, hk⟩ = tgt) ∨
          (f ⟨k, by omega⟩ = tgt ∧ f ⟨k + 1, hk⟩ = br) else False) ↔ k = k₀ := by
  let ib := pos br
  have hib_gt : 0 < ib.val := hpos_gt
  have hib_lt : ib.val < 17 := hpos_lt
  have hprev : G18.Adj (f ⟨ib.val - 1, by omega⟩) br := by
    have := hadj (ib.val - 1) (by omega)
    have heq : (⟨ib.val - 1 + 1, by omega⟩ : Fin 18) = ib := Fin.ext (by dsimp; omega)
    rwa [heq, hfpos br] at this
  have hnext : G18.Adj br (f ⟨ib.val + 1, by omega⟩) := by
    have := hadj ib.val (by omega)
    have heq : (⟨ib.val, by omega⟩ : Fin 18) = ib := Fin.ext rfl
    rwa [heq, hfpos br] at this
  have hdiff_nb : f ⟨ib.val - 1, by omega⟩ ≠ f ⟨ib.val + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (hbij.1 h); dsimp at this; omega
  rcases hnb_br _ hprev.symm with hp_oth | hp_tgt
  · have hn_tgt : f ⟨ib.val + 1, by omega⟩ = tgt :=
      (hnb_br _ hnext).resolve_left (fun hn_oth => hdiff_nb (hp_oth.trans hn_oth.symm))
    refine ⟨ib.val, Finset.mem_range.mpr hib_lt, fun k hk => ?_⟩
    have hk18 : k + 1 < 18 := by have := Finset.mem_range.mp hk; omega
    simp only [hk18, ↓reduceDIte]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · have := congrArg pos h1; rw [hposf] at this; exact congrArg Fin.val this
      · have := congrArg pos h2; rw [hposf] at this
        have hk_eq : k + 1 = ib.val := congrArg Fin.val this
        have hf_eq : f ⟨k, by omega⟩ = f ⟨ib.val - 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [h1, hp_oth] at hf_eq; exact absurd hf_eq.symm hoth_ne
    · rintro rfl
      left
      exact ⟨by
        have : (⟨ib.val, by omega⟩ : Fin 18) = ib := Fin.ext rfl
        rw [this, hfpos br], hn_tgt⟩
  · have hn_oth : f ⟨ib.val + 1, by omega⟩ = oth :=
      (hnb_br _ hnext).resolve_right (fun hn_tgt => hdiff_nb (hp_tgt.trans hn_tgt.symm))
    refine ⟨ib.val - 1, Finset.mem_range.mpr (by omega), fun k hk => ?_⟩
    have hk18 : k + 1 < 18 := by have := Finset.mem_range.mp hk; omega
    simp only [hk18, ↓reduceDIte]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · have := congrArg pos h1; rw [hposf] at this
        have hk_eq : k = ib.val := congrArg Fin.val this
        have hf_eq : f ⟨k + 1, hk18⟩ = f ⟨ib.val + 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [h2, hn_oth] at hf_eq; exact absurd hf_eq.symm hoth_ne
      · have := congrArg pos h2; rw [hposf] at this
        have hk_eq : k + 1 = ib.val := congrArg Fin.val this
        omega
    · rintro rfl
      right
      refine ⟨hp_tgt, ?_⟩
      have : (⟨ib.val - 1 + 1, hk18⟩ : Fin 18) = ib := Fin.ext (by dsimp; omega)
      rw [this, hfpos br]

private lemma G18_nb_16 (w : Fin 18) : G18.Adj 16 w → w = 0 ∨ w = 8 := by
  revert w; decide

private lemma G18_nb_17 (w : Fin 18) : G18.Adj 17 w → w = 4 ∨ w = 12 := by
  revert w; decide

private lemma G18_two_flips_contradiction (g : ℕ → Bool) (k₁ k₂ : ℕ)
    (hk₁_mem : k₁ ∈ Finset.range 17) (hk₂_mem : k₂ ∈ Finset.range 17) (hk12_ne : k₁ ≠ k₂)
    (hflt : ∀ k ∈ Finset.range 17, ((g k != g (k + 1)) = true) ↔ (k = k₁ ∨ k = k₂))
    (hend : (g 0 != g 17) = true) : False := by
  classical
  have hsum_eq : (∑ k ∈ Finset.range 17, if g k != g (k + 1) then 1 else 0) =
      (∑ k ∈ Finset.range 17, if k = k₁ ∨ k = k₂ then 1 else 0) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    by_cases hc : k = k₁ ∨ k = k₂
    · have hf_true : (g k != g (k + 1)) = true := (hflt k hk).mpr hc
      simp [hc, hf_true]
    · have hnf : ¬ ((g k != g (k + 1)) = true) := fun h => hc ((hflt k hk).mp h)
      simp [hc, hnf]
  have hfeq : ((Finset.range 17).filter fun k => k = k₁ ∨ k = k₂) = {k₁, k₂} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨hk₁_mem, Or.inl rfl⟩
      · exact ⟨hk₂_mem, Or.inr rfl⟩
  have hsum_two : (∑ k ∈ Finset.range 17, if g k != g (k + 1) then 1 else 0) = 2 := by
    rw [hsum_eq, ← Finset.card_filter, hfeq,
      Finset.card_insert_of_notMem (by simp [hk12_ne]), Finset.card_singleton]
  have hmod := sum_bool_flips_mod_two g 17
  rw [hsum_two, hend] at hmod
  simp at hmod

def inR18 (v : Fin 18) : Bool := decide (8 ≤ v.val ∧ v.val < 16)

private lemma inR18_flip_16_8 : (inR18 16 != inR18 8) = true := by decide
private lemma inR18_flip_8_16 : (inR18 8 != inR18 16) = true := by decide
private lemma inR18_flip_17_12 : (inR18 17 != inR18 12) = true := by decide
private lemma inR18_flip_12_17 : (inR18 12 != inR18 17) = true := by decide

private lemma G18_interior_of_split_ends
    (f : Fin 18 → Fin 18) (pos : Fin 18 → Fin 18) (hfpos : ∀ v : Fin 18, f (pos v) = v)
    (uL uR br : Fin 18)
    (huL_inR : inR18 uL = false) (huR_inR : inR18 uR = true)
    (h0_or : uL = f 0 ∨ uL = f ⟨17, by omega⟩)
    (hR_or : uR = f 0 ∨ uR = f ⟨17, by omega⟩)
    (hLne : br ≠ uL) (hRne : br ≠ uR) :
    0 < (pos br).val ∧ (pos br).val < 17 := by
  have hne0 : (pos br).val ≠ 0 := by
    intro h0
    have hf0 : f 0 = br := by rw [← (Fin.ext h0 : pos br = 0), hfpos]
    rcases h0_or with hL0 | hL17
    · exact hLne (hL0.trans hf0).symm
    · rcases hR_or with hR0 | hR17
      · exact hRne (hR0.trans hf0).symm
      · have : inR18 uL = inR18 uR := by rw [hL17, hR17]
        rw [huL_inR, huR_inR] at this; cases this
  have hne17 : (pos br).val ≠ 17 := by
    intro h17
    have hf17 : f ⟨17, by omega⟩ = br := by
      rw [← (Fin.ext h17 : pos br = ⟨17, by omega⟩), hfpos]
    rcases h0_or with hL0 | hL17
    · rcases hR_or with hR0 | hR17
      · have : inR18 uL = inR18 uR := by rw [hL0, hR0]
        rw [huL_inR, huR_inR] at this; cases this
      · exact hRne (hR17.trans hf17).symm
    · exact hLne (hL17.trans hf17).symm
  have := (pos br).isLt
  omega

private lemma fin18_ne_0_8 : (0 : Fin 18) ≠ 8 := by decide
private lemma fin18_ne_4_12 : (4 : Fin 18) ≠ 12 := by decide
private lemma fin18_ne_16_17 : (16 : Fin 18) ≠ 17 := by decide
private lemma fin18_ne_16_12 : (16 : Fin 18) ≠ 12 := by decide
private lemma fin18_ne_8_17 : (8 : Fin 18) ≠ 17 := by decide
private lemma fin18_ne_8_12 : (8 : Fin 18) ≠ 12 := by decide

private lemma G18_bridge_steps_ne (f : Fin 18 → Fin 18) (k₁ k₂ : ℕ)
    (hk₁_mem : k₁ ∈ Finset.range 17)
    (hk₁_iff : ∀ k ∈ Finset.range 17,
      (if hk : k + 1 < 18 then
        (f ⟨k, by omega⟩ = 16 ∧ f ⟨k + 1, hk⟩ = 8) ∨
        (f ⟨k, by omega⟩ = 8 ∧ f ⟨k + 1, hk⟩ = 16) else False) ↔ k = k₁)
    (hk₂_iff : ∀ k ∈ Finset.range 17,
      (if hk : k + 1 < 18 then
        (f ⟨k, by omega⟩ = 17 ∧ f ⟨k + 1, hk⟩ = 12) ∨
        (f ⟨k, by omega⟩ = 12 ∧ f ⟨k + 1, hk⟩ = 17) else False) ↔ k = k₂) :
    k₁ ≠ k₂ := by
  intro heq
  subst heq
  have h1 := (hk₁_iff k₁ hk₁_mem).mpr rfl
  have h2 := (hk₂_iff k₁ hk₁_mem).mpr rfl
  have hk18 : k₁ + 1 < 18 := by have := Finset.mem_range.mp hk₁_mem; omega
  simp only [hk18, ↓reduceDIte] at h1 h2
  rcases h1 with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> rcases h2 with ⟨ha2, _⟩ | ⟨ha2, _⟩
  · exact fin18_ne_16_17 (ha1.symm.trans ha2)
  · exact fin18_ne_16_12 (ha1.symm.trans ha2)
  · exact fin18_ne_8_17 (ha1.symm.trans ha2)
  · exact fin18_ne_8_12 (ha1.symm.trans ha2)

private lemma G18_flip_iff_bridges (f : Fin 18 → Fin 18)
    (hadj : ∀ k : ℕ, (hk : k + 1 < 18) → G18.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩))
    (k₁ k₂ : ℕ)
    (hk₁_iff : ∀ k ∈ Finset.range 17,
      (if hk : k + 1 < 18 then
        (f ⟨k, by omega⟩ = 16 ∧ f ⟨k + 1, hk⟩ = 8) ∨
        (f ⟨k, by omega⟩ = 8 ∧ f ⟨k + 1, hk⟩ = 16) else False) ↔ k = k₁)
    (hk₂_iff : ∀ k ∈ Finset.range 17,
      (if hk : k + 1 < 18 then
        (f ⟨k, by omega⟩ = 17 ∧ f ⟨k + 1, hk⟩ = 12) ∨
        (f ⟨k, by omega⟩ = 12 ∧ f ⟨k + 1, hk⟩ = 17) else False) ↔ k = k₂) :
    ∀ k ∈ Finset.range 17,
      (((if hk : k < 18 then inR18 (f ⟨k, hk⟩) else false) !=
        (if hk : k + 1 < 18 then inR18 (f ⟨k + 1, hk⟩) else false)) = true) ↔
      (k = k₁ ∨ k = k₂) := by
  intro k hk
  have hk0 : k < 18 := by have := Finset.mem_range.mp hk; omega
  have hk1 : k + 1 < 18 := by have := Finset.mem_range.mp hk; omega
  simp only [hk0, hk1, ↓reduceDIte]
  constructor
  · intro hfl
    rcases G18_cross_edges _ _ (hadj k hk1) hfl with h | h | h | h
    · exact Or.inl ((hk₁_iff k hk).mp (by simp [hk1, h]))
    · exact Or.inl ((hk₁_iff k hk).mp (by simp [hk1, h]))
    · exact Or.inr ((hk₂_iff k hk).mp (by simp [hk1, h]))
    · exact Or.inr ((hk₂_iff k hk).mp (by simp [hk1, h]))
  · rintro (rfl | rfl)
    · have h1 := (hk₁_iff k hk).mpr rfl
      simp only [hk1, ↓reduceDIte] at h1
      rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact inR18_flip_16_8
      · rw [e1, e2]; exact inR18_flip_8_16
    · have h2 := (hk₂_iff k hk).mpr rfl
      simp only [hk1, ↓reduceDIte] at h2
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact inR18_flip_17_12
      · rw [e1, e2]; exact inR18_flip_12_17

private lemma G18_split_ends_false (f : Fin 18 → Fin 18) (hbij : Function.Bijective f)
    (hadj : ∀ k : ℕ, (hk : k + 1 < 18) → G18.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩))
    (uL uR : Fin 18)
    (huL : 0 ≤ uL.val ∧ uL.val < 0 + 8) (huR : 8 ≤ uR.val ∧ uR.val < 8 + 8)
    (h0_or : uL = f 0 ∨ uL = f ⟨17, by omega⟩)
    (hR_or : uR = f 0 ∨ uR = f ⟨17, by omega⟩) : False := by
  have huL_inR : inR18 uL = false := by unfold inR18; rw [decide_eq_false_iff_not]; omega
  have huR_inR : inR18 uR = true := by unfold inR18; rw [decide_eq_true_eq]; omega
  have hend_diff : (inR18 (f 0) != inR18 (f ⟨17, by omega⟩)) = true := by
    rcases h0_or with h1 | h1 <;> rcases hR_or with h2 | h2
    · have : inR18 uL = inR18 uR := by rw [h1, h2]
      rw [huL_inR, huR_inR] at this; cases this
    · rw [← h1, ← h2, huL_inR, huR_inR]; rfl
    · rw [← h1, ← h2, huL_inR, huR_inR]; rfl
    · have : inR18 uL = inR18 uR := by rw [h1, h2]
      rw [huL_inR, huR_inR] at this; cases this
  let pos : Fin 18 → Fin 18 := Function.surjInv hbij.2
  have hfpos : ∀ v : Fin 18, f (pos v) = v := Function.surjInv_eq hbij.2
  have hposf : ∀ i : Fin 18, pos (f i) = i := fun i => hbij.1 (hfpos (f i))
  have h16_int := G18_interior_of_split_ends f pos hfpos uL uR 16 huL_inR huR_inR h0_or hR_or
    (fun h => by subst h; dsimp at huL; omega) (fun h => by subst h; dsimp at huR; omega)
  have h17_int := G18_interior_of_split_ends f pos hfpos uL uR 17 huL_inR huR_inR h0_or hR_or
    (fun h => by subst h; dsimp at huL; omega) (fun h => by subst h; dsimp at huR; omega)
  obtain ⟨k₁, hk₁_mem, hk₁_iff⟩ :=
    G18_exists_bridge_step f hbij hadj pos hfpos hposf 16 8 0 h16_int.1 h16_int.2
      G18_nb_16 fin18_ne_0_8
  obtain ⟨k₂, hk₂_mem, hk₂_iff⟩ :=
    G18_exists_bridge_step f hbij hadj pos hfpos hposf 17 12 4 h17_int.1 h17_int.2
      G18_nb_17 fin18_ne_4_12
  exact G18_two_flips_contradiction
    (fun k => if hk : k < 18 then inR18 (f ⟨k, hk⟩) else false)
    k₁ k₂ hk₁_mem hk₂_mem
    (G18_bridge_steps_ne f k₁ k₂ hk₁_mem hk₁_iff hk₂_iff)
    (G18_flip_iff_bridges f hadj k₁ k₂ hk₁_iff hk₂_iff)
    (by simpa using hend_diff)

lemma G18_not_hamiltonian_path :
    ¬ ∃ a b : Fin 18, ∃ p : G18.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  obtain ⟨f, hbij, hadj⟩ := exists_bijective_chain_of_hamiltonian p hp
  by_cases hL : ∀ v : Fin 18, 0 ≤ v.val ∧ v.val < 0 + 8 → v ≠ f 0 ∧ v ≠ f ⟨17, by omega⟩
  · exact G18_no_lobe_without_endpoints f hbij hadj 0 (Or.inl rfl) hL
  · by_cases hR : ∀ v : Fin 18, 8 ≤ v.val ∧ v.val < 8 + 8 → v ≠ f 0 ∧ v ≠ f ⟨17, by omega⟩
    · exact G18_no_lobe_without_endpoints f hbij hadj 8 (Or.inr rfl) hR
    · push Not at hL hR
      obtain ⟨uL, huL, huL_imp⟩ := hL
      obtain ⟨uR, huR, huR_imp⟩ := hR
      have h0_or : uL = f 0 ∨ uL = f ⟨17, by omega⟩ := by
        by_cases h : uL = f 0
        · exact Or.inl h
        · exact Or.inr (huL_imp h)
      have hR_or : uR = f 0 ∨ uR = f ⟨17, by omega⟩ := by
        by_cases h : uR = f 0
        · exact Or.inl h
        · exact Or.inr (huR_imp h)
      exact G18_split_ends_false f hbij hadj uL uR huL huR h0_or hR_or

private lemma G18_compl_second_max (inst : DecidableRel G18ᶜ.Adj) :
    1 + (@degreeSequenceMirror (Fin 18) _ G18ᶜ inst).getD (Fintype.card (Fin 18) - 2) 0 ≤
      (Finset.univ : Finset (Fin 18)).card := by
  rw [@G18_compl_degreeSequence inst, Finset.card_univ, Fintype.card_fin]
  decide

def G18Graph : SimpleGraph (Fin 18) := G18

instance instDecidableRelG18Graph : DecidableRel G18Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (G18.Adj u v))

private lemma G18Graph_connected : G18Graph.Connected := G18_connected

private lemma G18Graph_not_ham :
    ¬ ∃ a b : Fin 18, ∃ p : G18Graph.Walk a b, p.IsHamiltonian := G18_not_hamiltonian_path

private lemma G18Graph_indepNeighbors (v : Fin 18) :
    indepNeighborsCardMirror G18Graph v = 2 := G18_indepNeighbors_eq_two v

private lemma G18Graph_compl_second_max (inst : DecidableRel G18Graphᶜ.Adj) :
    1 + (@degreeSequenceMirror (Fin 18) _ G18Graphᶜ inst).getD (Fintype.card (Fin 18) - 2) 0 ≤
      (Finset.univ : Finset (Fin 18)).card :=
  G18_compl_second_max inst

private lemma card_univ_le_filter_of_forall {α : Type*} [Fintype α]
    (p : α → Prop) {dec : DecidablePred p} (hp : ∀ v : α, p v) :
    (Finset.univ : Finset α).card ≤ (@Finset.filter α p dec Finset.univ).card :=
  Finset.card_le_card (fun v _ =>
    (@Finset.mem_filter α p dec Finset.univ v).mpr ⟨Finset.mem_univ v, hp v⟩)

theorem conjecture193_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCardMirror G w ≤ indepNeighborsCardMirror G v
      1 + (degreeSequenceMirror Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hAll
  refine G18Graph_not_ham (hAll (Fin 18) G18Graph G18Graph_connected (by decide) ?_)
  refine le_trans (G18Graph_compl_second_max _) (card_univ_le_filter_of_forall _ (fun v w => ?_))
  rw [G18Graph_indepNeighbors w, G18Graph_indepNeighbors v]

/-- Pure `List`/`Bool` BFS connectedness check on `Fin 18 \ {x}` to certify `κ(G18) ≥ 2`. -/
def start18 (x : Fin 18) : Fin 18 := if x == 0 then 1 else 0

def delOneStep18 (x : Fin 18) (cur : List (Fin 18)) : List (Fin 18) :=
  (List.finRange 18).filter fun w =>
    (w != x) && (cur.elem w || (nb18 w).any (fun v => cur.elem v))

def delOneReachableAll18 (x : Fin 18) : Bool :=
  let reached := (delOneStep18 x)^[11] [start18 x]
  (List.finRange 18).all fun w => (w == x) || reached.elem w

lemma G18_delOne_all_connected :
    (List.finRange 18).all delOneReachableAll18 = true := by decide

lemma G18_vertexConnectivity_ge_two : 2 ≤ vertexConnectivityMirror G18 := by
  classical
  unfold vertexConnectivityMirror
  rw [Fintype.card_fin]
  simp only [show ¬ (18 ≤ 1) by omega, ↓reduceIte]
  apply le_csInf
  · refine ⟨17, Finset.univ.erase 0, ?_, Or.inr ?_⟩
    · simp
    · simp
  · rintro k ⟨S, rfl, hdisc | hcard17⟩
    · by_contra hlt2
      interval_cases hSc : S.card
      · have hemp : S = ∅ := Finset.card_eq_zero.mp hSc
        apply hdisc
        rw [hemp, Finset.coe_empty, Set.compl_empty]
        exact G18.induceUnivIso.connected_iff.mpr G18_connected
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSc
        apply hdisc
        have hx_ok : delOneReachableAll18 x = true :=
          List.all_eq_true.mp G18_delOne_all_connected x (List.mem_finRange x)
        have hstart_ne : start18 x ≠ x := by
          dsimp [start18]
          by_cases hx0 : x = 0
          · subst hx0; decide
          · rw [beq_false_of_ne hx0]; exact Ne.symm hx0
        let start' : ↥(({x} : Finset (Fin 18)) : Set (Fin 18))ᶜ :=
          ⟨start18 x, by simp [hstart_ne]⟩
        have hreach_step : ∀ (m : ℕ) (w : Fin 18) (hw : w ∈ (delOneStep18 x)^[m] [start18 x]),
            ∃ hw' : w ∈ (({x} : Finset (Fin 18)) : Set (Fin 18))ᶜ,
              (G18.induce ((({x} : Finset (Fin 18)) : Set (Fin 18))ᶜ)).Reachable
                start' ⟨w, hw'⟩ := by
          intro m
          induction m with
          | zero =>
            intro w hw
            rw [Function.iterate_zero_apply, List.mem_singleton] at hw
            subst hw
            exact ⟨start'.2, Reachable.refl _⟩
          | succ m ih =>
            intro w hw
            rw [Function.iterate_succ_apply'] at hw
            simp only [delOneStep18, List.mem_filter, List.mem_finRange, true_and,
              Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, List.any_eq_true] at hw
            obtain ⟨hw_ne, hcur | ⟨v, hv_nb, hv_cur⟩⟩ := hw
            · exact ih w (List.mem_of_elem_eq_true hcur)
            · have hw_compl : w ∈ (({x} : Finset (Fin 18)) : Set (Fin 18))ᶜ := by simp [hw_ne]
              obtain ⟨hv_compl, hrv⟩ := ih v (List.mem_of_elem_eq_true hv_cur)
              have hadj_wv : G18.Adj w v := List.elem_eq_true_of_mem hv_nb
              exact ⟨hw_compl, hrv.trans (Adj.reachable hadj_wv.symm)⟩
        refine @Connected.mk _ _ (fun u v => ?_) ⟨start'⟩
        have hu_ne : u.1 ≠ x := by simpa using u.2
        have hv_ne : v.1 ≠ x := by simpa using v.2
        have hu_mem : u.1 ∈ (delOneStep18 x)^[11] [start18 x] := by
          have h1 := List.all_eq_true.mp hx_ok u.1 (List.mem_finRange u.1)
          rw [Bool.or_eq_true] at h1
          rcases h1 with heq | helem
          · exact False.elim (hu_ne (eq_of_beq heq))
          · exact List.mem_of_elem_eq_true helem
        have hv_mem : v.1 ∈ (delOneStep18 x)^[11] [start18 x] := by
          have h1 := List.all_eq_true.mp hx_ok v.1 (List.mem_finRange v.1)
          rw [Bool.or_eq_true] at h1
          rcases h1 with heq | helem
          · exact False.elim (hv_ne (eq_of_beq heq))
          · exact List.mem_of_elem_eq_true helem
        obtain ⟨_, hru⟩ := hreach_step 11 u.1 hu_mem
        obtain ⟨_, hrv⟩ := hreach_step 11 v.1 hv_mem
        exact hru.symm.trans hrv
    · omega

theorem conjecture202_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      Finset.univ.sup (fun v => indepNeighborsCardMirror G v) ≤ vertexConnectivityMirror G →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hAll
  refine G18_not_hamiltonian_path (hAll (Fin 18) G18 G18_connected (by decide) ?_)
  refine le_trans ?_ G18_vertexConnectivity_ge_two
  apply Finset.sup_le
  intro v _
  rw [G18_indepNeighbors_eq_two v]

end Conjectures193And202

/-! ## Section 10: Theorem 9 — Conjecture 204 (`8`-Vertex `3 × 5` Bipartite Counterexample) -/

section Conjecture204

def edges204 : List (Fin 8 × Fin 8) :=
  [(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(1,7),(2,3),(2,4),(2,6),(2,7)]

def adj204 (u v : Fin 8) : Bool :=
  edges204.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G204 : SimpleGraph (Fin 8) := ofAdj adj204 (by decide) (by decide)

def parent204 : Fin 8 → Fin 8
  | 0 => 0
  | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0
  | 1 => 3 | 2 => 3
  | _ => 1

def depth204 : Fin 8 → ℕ
  | 0 => 0
  | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1
  | 1 => 2 | 2 => 2
  | _ => 3

lemma G204_connected : G204.Connected :=
  connected_of_parent G204 0 parent204 depth204 (by decide)

def complDeg204 : Fin 8 → ℕ
  | 0 => 3 | 1 => 3 | 2 => 3
  | 3 => 4 | 4 => 4
  | _ => 5

lemma G204_compl_degree_eq (v : Fin 8) : G204ᶜ.degree v = complDeg204 v := by
  rw [compl_degree_ofAdj_eq]; revert v; decide

lemma G204_compl_degreeSequence :
    degreeSequenceMirror G204ᶜ = [3, 3, 3, 4, 4, 5, 5, 5] := by
  unfold degreeSequenceMirror
  have hmap : (Finset.univ.val.map fun v : Fin 8 => G204ᶜ.degree v) =
      (Finset.univ.val.map complDeg204) := by
    congr 1; funext v; exact G204_compl_degree_eq v
  rw [hmap]
  apply multiset_sort_le_eq_of_perm (by decide)
  have huniv : (Finset.univ : Finset (Fin 8)).val = ↑(List.finRange 8) := by
    have hfin : (Finset.univ : Finset (Fin 8)) = (List.finRange 8).toFinset := by decide
    rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange 8)]
  rw [huniv, Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr (by decide)

def embC6Map204 : Fin 6 → Fin 8
  | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 7 | 4 => 2 | _ => 6

lemma G204_has_induced_C6 : (cycleGraph 6).IsIndContained G204 := by
  refine ⟨{ toFun := embC6Map204, inj' := by decide, map_rel_iff' := ?_ }⟩
  intro a b
  change G204.Adj (embC6Map204 a) (embC6Map204 b) ↔ (cycleGraph 6).Adj a b
  rw [cycleGraph_adj (n := 4)]
  revert b a; decide

lemma G204_circ_ind_ge : 6 ≤ sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G204} := by
  apply le_csSup
  · refine ⟨8, ?_⟩
    rintro k ⟨_, ⟨emb⟩⟩
    have := Fintype.card_le_of_injective emb emb.injective
    simpa using this
  · exact ⟨by omega, G204_has_induced_C6⟩

lemma G204_not_hamiltonian_path :
    ¬ ∃ a b : Fin 8, ∃ p : G204.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  obtain ⟨f, hbij, hadj⟩ := exists_bijective_chain_of_hamiltonian p hp
  -- In each of the 4 disjoint consecutive pairs `(2m, 2m+1)`, at least one endpoint lies in `{0, 1, 2}`!
  have hpair : ∀ m : Fin 4,
      (f ⟨2 * m.val, by omega⟩).val < 3 ∨ (f ⟨2 * m.val + 1, by omega⟩).val < 3 := by
    intro m
    have ha := hadj (2 * m.val) (by omega)
    have hbip : ∀ u v : Fin 8, G204.Adj u v → u.val < 3 ∨ v.val < 3 := by decide
    exact hbip _ _ ha
  let pickIdx : Fin 4 → Fin 8 := fun m =>
    if (f ⟨2 * m.val, by omega⟩).val < 3 then ⟨2 * m.val, by omega⟩ else ⟨2 * m.val + 1, by omega⟩
  have hpick_lt3 : ∀ m : Fin 4, (f (pickIdx m)).val < 3 := by
    intro m
    dsimp [pickIdx]
    split_ifs with h
    · exact h
    · exact (hpair m).resolve_left h
  let g : Fin 4 → Fin 3 := fun m => ⟨(f (pickIdx m)).val, hpick_lt3 m⟩
  have hg_inj : Function.Injective g := by
    intro m₁ m₂ hgm
    have hval_eq : (g m₁).val = (g m₂).val := congrArg Fin.val hgm
    have hfeq : f (pickIdx m₁) = f (pickIdx m₂) := Fin.ext hval_eq
    have hpeq : pickIdx m₁ = pickIdx m₂ := hbij.1 hfeq
    have hval := congrArg (fun x : Fin 8 => x.val / 2) hpeq
    have hdiv : ∀ m : Fin 4, (pickIdx m).val / 2 = m.val := by
      intro m
      dsimp [pickIdx]
      split_ifs <;> (dsimp; omega)
    rw [hdiv m₁, hdiv m₂] at hval
    exact Fin.ext hval
  have hle := Fintype.card_le_of_injective g hg_inj
  simp at hle

theorem conjecture204_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequenceMirror Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hAll
  refine G204_not_hamiltonian_path (hAll (Fin 8) G204 G204_connected (by decide) ?_)
  rw [G204_compl_degreeSequence, Fintype.card_fin]
  have hnot_odd : ¬ Odd (8 : ℕ) := by decide
  simp only [hnot_odd, ↓reduceIte]
  have h3 : ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (8 / 2 - 1) 0 = 4 := rfl
  have h4 : ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (8 / 2) 0 = 4 := rfl
  rw [h3, h4]
  have hc6 : (6 : ℝ) ≤ ((sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G204} : ℕ) : ℝ) := by
    exact_mod_cast G204_circ_ind_ge
  push_cast
  linarith

end Conjecture204

/-! ## Section 11: Theorem 10 — Conjecture 212 (`11`-Vertex `2`-Cut Non-Traceable Counterexample) -/

section Conjecture212

def edges212 : List (Fin 11 × Fin 11) :=
  [(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,6),(1,7),(2,9),(2,10),(3,9),(3,10),
   (4,9),(4,10),(5,8),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10)]

def adj212 (u v : Fin 11) : Bool :=
  edges212.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G212 : SimpleGraph (Fin 11) := ofAdj adj212 (by decide) (by decide)

def parent212 : Fin 11 → Fin 11
  | 0 => 0
  | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0
  | 1 => 6
  | _ => 9

def depth212 : Fin 11 → ℕ
  | 0 => 0
  | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1
  | _ => 2

lemma G212_connected : G212.Connected :=
  connected_of_parent G212 0 parent212 depth212 (by decide)

def complDeg212 : Fin 11 → ℕ
  | 9 => 3 | 10 => 3
  | 0 => 4 | 6 => 4 | 7 => 4 | 8 => 4
  | _ => 8

lemma G212_compl_degree_eq (v : Fin 11) : G212ᶜ.degree v = complDeg212 v := by
  rw [compl_degree_ofAdj_eq]; revert v; decide

lemma G212_compl_degreeSequence :
    degreeSequenceMirror G212ᶜ = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
  unfold degreeSequenceMirror
  have hmap : (Finset.univ.val.map fun v : Fin 11 => G212ᶜ.degree v) =
      (Finset.univ.val.map complDeg212) := by
    congr 1; funext v; exact G212_compl_degree_eq v
  rw [hmap]
  apply multiset_sort_le_eq_of_perm (by decide)
  have huniv : (Finset.univ : Finset (Fin 11)).val = ↑(List.finRange 11) := by
    have hfin : (Finset.univ : Finset (Fin 11)) = (List.finRange 11).toFinset := by decide
    rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange 11)]
  rw [huniv, Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr (by decide)

lemma G212_minDegree : G212.minDegree = 2 := by
  apply le_antisymm
  · have h1 : G212.degree 1 = 2 := by rw [degree_ofAdj_eq]; decide
    rw [← h1]; exact G212.minDegree_le_degree 1
  · refine G212.le_minDegree_of_forall_le_degree 2 (fun v => ?_)
    rw [degree_ofAdj_eq]; revert v; decide

lemma G212_not_hamiltonian_path :
    ¬ ∃ a b : Fin 11, ∃ p : G212.Walk a b, p.IsHamiltonian := by
  classical
  rintro ⟨a, b, p, hp⟩
  obtain ⟨f, hbij, hadj⟩ := exists_bijective_chain_of_hamiltonian p hp
  let pos : Fin 11 → Fin 11 := Function.surjInv hbij.2
  have hfpos : ∀ v : Fin 11, f (pos v) = v := Function.surjInv_eq hbij.2
  have hpos_inj : Function.Injective pos := fun u v h => by
    rw [← hfpos u, ← hfpos v, h]
  have hnb234 : ∀ u w : Fin 11, (u = 2 ∨ u = 3 ∨ u = 4) → G212.Adj u w → w = 9 ∨ w = 10 := by
    decide
  let i2 := (pos 2).val; let i3 := (pos 3).val; let i4 := (pos 4).val
  let x := (pos 9).val; let y := (pos 10).val
  have hlt : i2 < 11 ∧ i3 < 11 ∧ i4 < 11 ∧ x < 11 ∧ y < 11 :=
    ⟨(pos 2).isLt, (pos 3).isLt, (pos 4).isLt, (pos 9).isLt, (pos 10).isLt⟩
  have hne23 : i2 ≠ i3 := fun h => (by decide : (2 : Fin 11) ≠ 3) (hpos_inj (Fin.ext h))
  have hne24 : i2 ≠ i4 := fun h => (by decide : (2 : Fin 11) ≠ 4) (hpos_inj (Fin.ext h))
  have hne34 : i3 ≠ i4 := fun h => (by decide : (3 : Fin 11) ≠ 4) (hpos_inj (Fin.ext h))
  have hne2x : i2 ≠ x := fun h => (by decide : (2 : Fin 11) ≠ 9) (hpos_inj (Fin.ext h))
  have hne2y : i2 ≠ y := fun h => (by decide : (2 : Fin 11) ≠ 10) (hpos_inj (Fin.ext h))
  have hne3x : i3 ≠ x := fun h => (by decide : (3 : Fin 11) ≠ 9) (hpos_inj (Fin.ext h))
  have hne3y : i3 ≠ y := fun h => (by decide : (3 : Fin 11) ≠ 10) (hpos_inj (Fin.ext h))
  have hne4x : i4 ≠ x := fun h => (by decide : (4 : Fin 11) ≠ 9) (hpos_inj (Fin.ext h))
  have hne4y : i4 ≠ y := fun h => (by decide : (4 : Fin 11) ≠ 10) (hpos_inj (Fin.ext h))
  have hpred : ∀ u : Fin 11, (u = 2 ∨ u = 3 ∨ u = 4) → 0 < (pos u).val →
      (pos u).val - 1 = x ∨ (pos u).val - 1 = y := by
    intro u hu hpos
    have ha := hadj ((pos u).val - 1) (by have := (pos u).isLt; omega)
    have heq : (⟨(pos u).val - 1 + 1, by have := (pos u).isLt; omega⟩ : Fin 11) = pos u :=
      Fin.ext (by dsimp; omega)
    rw [heq, hfpos u] at ha
    rcases hnb234 u _ hu ha.symm with h9 | h10
    · left
      have := congrArg pos h9
      rw [show pos (f _) = _ from hbij.1 (hfpos _)] at this
      exact congrArg Fin.val this
    · right
      have := congrArg pos h10
      rw [show pos (f _) = _ from hbij.1 (hfpos _)] at this
      exact congrArg Fin.val this
  have hsucc : ∀ u : Fin 11, (u = 2 ∨ u = 3 ∨ u = 4) → (pos u).val + 1 < 11 →
      (pos u).val + 1 = x ∨ (pos u).val + 1 = y := by
    intro u hu hlt11
    have ha := hadj (pos u).val hlt11
    have heq : (⟨(pos u).val, by omega⟩ : Fin 11) = pos u := Fin.ext rfl
    rw [heq, hfpos u] at ha
    rcases hnb234 u _ hu ha with h9 | h10
    · left
      have := congrArg pos h9
      rw [show pos (f _) = _ from hbij.1 (hfpos _)] at this
      exact congrArg Fin.val this
    · right
      have := congrArg pos h10
      rw [show pos (f _) = _ from hbij.1 (hfpos _)] at this
      exact congrArg Fin.val this
  have p2l := hpred 2 (Or.inl rfl); have p2r := hsucc 2 (Or.inl rfl)
  have p3l := hpred 3 (Or.inr (Or.inl rfl)); have p3r := hsucc 3 (Or.inr (Or.inl rfl))
  have p4l := hpred 4 (Or.inr (Or.inr rfl)); have p4r := hsucc 4 (Or.inr (Or.inr rfl))
  change (0 < i2 → i2 - 1 = x ∨ i2 - 1 = y) at p2l
  change (i2 + 1 < 11 → i2 + 1 = x ∨ i2 + 1 = y) at p2r
  change (0 < i3 → i3 - 1 = x ∨ i3 - 1 = y) at p3l
  change (i3 + 1 < 11 → i3 + 1 = x ∨ i3 + 1 = y) at p3r
  change (0 < i4 → i4 - 1 = x ∨ i4 - 1 = y) at p4l
  change (i4 + 1 < 11 → i4 + 1 = x ∨ i4 + 1 = y) at p4r
  omega

theorem conjecture212_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequenceMirror Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hAll
  refine G212_not_hamiltonian_path (hAll (Fin 11) G212 G212_connected (by decide) ?_)
  rw [G212_compl_degreeSequence, Fintype.card_fin]
  have hodd : Odd (11 : ℕ) := by decide
  simp only [hodd, ↓reduceIte]
  have h5 : ([3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] : List ℕ).getD (11 / 2) 0 = 4 := rfl
  rw [h5]
  have hA_eq : (Finset.univ.filter fun v : Fin 11 => G212.degree v = G212.minDegree) =
      ({1, 2, 3, 4, 5} : Finset (Fin 11)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G212_minDegree, degree_ofAdj_eq]
    revert v; decide
  refine le_trans (b := ((6 : ℕ) : ℝ)) (by norm_num) (Nat.cast_le.mpr ?_)
  let W : Finset (Fin 11) := ([0, 6, 7, 8, 9, 10] : List (Fin 11)).toFinset
  have hWc : W.card = 6 := by
    dsimp [W]; rw [List.toFinset_card_of_nodup (by decide)]; rfl
  rw [← hWc]
  refine Finset.card_le_card (fun v hvW => ?_)
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hA_eq]
  simp only [W, List.mem_toFinset] at hvW
  revert hvW v; decide

end Conjecture212

/-! ## Section 12: Theorem 11 — Conjecture 401a (`19`-Vertex `8`-Leaf Clique-Halfgraph Witness) -/

section Conjecture401a

def adj401a (u v : Fin 19) : Bool :=
  (u != v) &&
  ((decide (u.val < 6) && decide (v.val < 6)) ||
   (decide (u.val < 6) && decide (6 ≤ v.val) && decide (v.val < 11) && decide (u.val + 5 ≤ v.val)) ||
   (decide (v.val < 6) && decide (6 ≤ u.val) && decide (u.val < 11) && decide (v.val + 5 ≤ u.val)) ||
   ((u.val == 0) && decide (11 ≤ v.val)) ||
   ((v.val == 0) && decide (11 ≤ u.val)))

lemma adj401a_symm : ∀ u v : Fin 19, adj401a u v = adj401a v u := by decide
lemma adj401a_irrefl : ∀ u : Fin 19, adj401a u u = false := by decide

abbrev G401a : SimpleGraph (Fin 19) := ofAdj adj401a adj401a_symm adj401a_irrefl

def deg401a : Fin 19 → ℕ
  | 0 => 18 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 6
  | 6 => 2 | 7 => 3 | 8 => 4 | 9 => 5 | 10 => 6
  | _ => 1

lemma G401a_degree_eq (v : Fin 19) : G401a.degree v = deg401a v := by
  rw [degree_ofAdj_eq]; revert v; decide

lemma G401a_connected : G401a.Connected := by
  have hstar : ∀ v : Fin 19, v ≠ 0 → G401a.Adj 0 v := by decide
  refine Connected.mk (fun u v => ?_)
  have hu : G401a.Reachable 0 u := by
    by_cases h0 : u = 0
    · subst h0; exact Reachable.refl _
    · exact (hstar u h0).reachable
  have hv : G401a.Reachable 0 v := by
    by_cases h0 : v = 0
    · subst h0; exact Reachable.refl _
    · exact (hstar v h0).reachable
  exact hu.symm.trans hv

/-- `10 ≤ γ_2(G401a)`: all `8` leaves `{11..18}` must belong to any `2`-dominating set `D`, and
none of `{11..18}` is adjacent to `{1, 2}`, forcing `|D \ {11..18}| ≥ 2`. -/
lemma G401a_kDom2_ge : 10 ≤ kDominationNumberMirror G401a 2 := by
  have hleaf_list : ∀ u : Fin 19,
      u ∈ ([11, 12, 13, 14, 15, 16, 17, 18] : List (Fin 19)) →
      ∀ z : Fin 19, G401a.Adj u z → z = 0 := by decide
  have hno_leaf_list : ∀ u : Fin 19, (u = 1 ∨ u = 2) →
      ∀ z : Fin 19, z ∈ ([11, 12, 13, 14, 15, 16, 17, 18] : List (Fin 19)) →
      ¬ G401a.Adj u z := by decide
  unfold kDominationNumberMirror
  apply le_csInf
  · exact ⟨19, Finset.univ, fun _ hv => False.elim (hv (Finset.mem_univ _)), Finset.card_fin 19⟩
  · rintro n ⟨D, hD, rfl⟩
    let L : Finset (Fin 19) := ([11, 12, 13, 14, 15, 16, 17, 18] : List (Fin 19)).toFinset
    have hL_card : L.card = 8 := by
      dsimp [L]
      rw [List.toFinset_card_of_nodup (by decide)]
      rfl
    have hL_sub : L ⊆ D := by
      intro v hvL
      by_contra hvD
      have hge2 := hD v hvD
      have hle1 : (D.filter (G401a.Adj v)).card ≤ 1 := by
        have hsub : D.filter (G401a.Adj v) ⊆ ({0} : Finset (Fin 19)) := by
          intro w hw
          rw [Finset.mem_singleton]
          exact hleaf_list v (List.mem_toFinset.mp hvL) w (Finset.mem_filter.mp hw).2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    have hrem_ge2 : 2 ≤ (D \ L).card := by
      by_contra hlt2
      have h1_not_L : (1 : Fin 19) ∉ L := by simp only [L, List.mem_toFinset]; decide
      have h2_not_L : (2 : Fin 19) ∉ L := by simp only [L, List.mem_toFinset]; decide
      by_cases h1D : (1 : Fin 19) ∈ D
      · have h1DL : (1 : Fin 19) ∈ D \ L := Finset.mem_sdiff.mpr ⟨h1D, h1_not_L⟩
        have h2notD : (2 : Fin 19) ∉ D := by
          intro h2D
          have hsub : ({1, 2} : Finset (Fin 19)) ⊆ D \ L := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact h1DL
            · rw [Finset.mem_singleton.mp hz2]
              exact Finset.mem_sdiff.mpr ⟨h2D, h2_not_L⟩
          have := Finset.card_le_card hsub
          have hc2 : ({1, 2} : Finset (Fin 19)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
          omega
        have hge2 := hD 2 h2notD
        have hflt_sub : D.filter (G401a.Adj 2) ⊆ D \ L := by
          intro w hw
          obtain ⟨hwD, hadj⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_sdiff.mpr
            ⟨hwD, fun hwL => hno_leaf_list 2 (Or.inr rfl) w (List.mem_toFinset.mp hwL) hadj⟩
        have := Finset.card_le_card hflt_sub
        omega
      · have hge2 := hD 1 h1D
        have hflt_sub : D.filter (G401a.Adj 1) ⊆ D \ L := by
          intro w hw
          obtain ⟨hwD, hadj⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_sdiff.mpr
            ⟨hwD, fun hwL => hno_leaf_list 1 (Or.inl rfl) w (List.mem_toFinset.mp hwL) hadj⟩
        have := Finset.card_le_card hflt_sub
        omega
    have heq : (D \ L).card + L.card = D.card := Finset.card_sdiff_add_card_eq_card hL_sub
    omega

def fastDist401a (u v : Fin 19) : ℕ :=
  if u == v then 0 else if adj401a u v then 1 else 2

lemma G401a_dist_eq (u v : Fin 19) : G401a.dist u v = fastDist401a u v := by
  have hstar : ∀ x : Fin 19, x ≠ 0 → G401a.Adj 0 x := by decide
  unfold fastDist401a
  by_cases huv : u = v
  · subst huv; simp
  · simp only [beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < G401a.dist u v := (pos_dist_iff_of_connected G401a_connected u v).mpr huv
    by_cases hadj : adj401a u v = true
    · simp only [hadj, ↓reduceIte]
      have hle1 : G401a.dist u v ≤ 1 := dist_le (Walk.cons (show G401a.Adj u v from hadj) Walk.nil)
      omega
    · have hfalse : adj401a u v = false := Bool.eq_false_iff.mpr hadj
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hu0 : u ≠ 0 := fun h => by subst h; exact hadj (hstar v (Ne.symm huv))
      have hv0 : v ≠ 0 := fun h => by subst h; exact hadj (hstar u huv).symm
      have hle2 : G401a.dist u v ≤ 2 :=
        dist_le (Walk.cons (hstar u hu0).symm (Walk.cons (hstar v hv0) Walk.nil))
      have hne1 : G401a.dist u v ≠ 1 := by
        intro h1
        obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G401a.dist u v ≠ 0)
        rw [h1] at hp
        cases p with
        | nil => simp at hp
        | cons hstep q =>
          cases q with
          | nil => exact hadj hstep
          | cons _ _ => simp at hp
      omega

def dispList401a : Fin 19 → List ℕ
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  | 1 => [2, 3, 4, 5, 6, 7, 8, 9, 18]
  | 2 => [3, 4, 5, 6, 7, 8, 10, 18]
  | 3 => [4, 5, 6, 7, 9, 10, 18]
  | 4 => [5, 6, 8, 9, 10, 18]
  | 5 => [6, 7, 8, 9, 10, 18]
  | 6 => [10, 18]
  | 7 => [9, 10, 18]
  | 8 => [8, 9, 10, 18]
  | 9 => [7, 8, 9, 10, 18]
  | 10 => [6, 7, 8, 9, 10, 18]
  | _ => [18]

private lemma dispList401a_fwd :
    ∀ (v w : Fin 19), G401a.Adj v w → deg401a w ∈ dispList401a v := by decide

private lemma dispList401a_lt :
    ∀ (v : Fin 19) (d : ℕ), d ∈ dispList401a v → d < 19 := by decide

private lemma dispList401a_bwd :
    ∀ (v d' : Fin 19), d'.val ∈ dispList401a v →
      ∃ w : Fin 19, G401a.Adj v w ∧ deg401a w = d'.val := by decide

private lemma dispList401a_nodup (v : Fin 19) : (dispList401a v).Nodup := by
  revert v; decide

lemma G401a_disp_eq (v : Fin 19) :
    ((G401a.neighborFinset v).image fun w => G401a.degree w).card = (dispList401a v).length := by
  have himg : (G401a.neighborFinset v).image (fun w => G401a.degree w) =
      (dispList401a v).toFinset := by
    ext d
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, G401a_degree_eq,
      List.mem_toFinset]
    constructor
    · rintro ⟨w, hadj, rfl⟩
      exact dispList401a_fwd v w hadj
    · intro hd
      exact dispList401a_bwd v ⟨d, dispList401a_lt v d hd⟩ hd
  rw [himg, List.toFinset_card_of_nodup (dispList401a_nodup v)]

private lemma G401a_Tmax :
    (Finset.univ.sup fun v : Fin 19 => ∑ w : Fin 19, G401a.dist v w) = 35 := by
  have h1 : (fun v : Fin 19 => ∑ w : Fin 19, G401a.dist v w) =
      (fun v : Fin 19 => ((List.finRange 19).map (fastDist401a v)).sum) := by
    funext v
    rw [sum_fin_eq_map_finRange]
    exact congrArg List.sum (List.map_congr_left (fun w _ => G401a_dist_eq v w))
  have h2 : (Finset.univ.sup fun v : Fin 19 => ∑ w : Fin 19, G401a.dist v w) =
      (((List.finRange 19).map
        (fun v => ((List.finRange 19).map (fastDist401a v)).sum)).foldl max 0) := by
    rw [h1]
    exact sup_fin_eq_foldl_max _
  exact h2.trans (by decide)

private lemma G401a_disp_sum :
    (∑ v : Fin 19, ((G401a.neighborFinset v).image fun w => G401a.degree w).card) = 74 := by
  have h1 :
      (fun v : Fin 19 => ((G401a.neighborFinset v).image fun w => G401a.degree w).card) =
        (fun v : Fin 19 => (dispList401a v).length) :=
    funext G401a_disp_eq
  have h2 :
      (∑ v : Fin 19, ((G401a.neighborFinset v).image fun w => G401a.degree w).card) =
        (((List.finRange 19).map (fun v => (dispList401a v).length)).sum) := by
    rw [h1]
    exact sum_fin_eq_map_finRange _
  exact h2.trans (by decide)

theorem conjecture401a_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (kDominationNumberMirror G 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  intro hAll
  have h19 := hAll (Fin 19) G401a G401a_connected (by decide)
  dsimp only at h19
  rw [G401a_Tmax, G401a_disp_sum, Fintype.card_fin] at h19
  push_cast at h19
  have hfl : ⌊(35 : ℝ) / ((74 : ℝ) / (19 : ℝ))⌋ ≤ (8 : ℤ) := by
    rw [Int.floor_le_iff]
    norm_num
  have hg2 : (10 : ℤ) ≤ (kDominationNumberMirror G401a 2 : ℤ) := by exact_mod_cast G401a_kDom2_ge
  omega

end Conjecture401a

end WowiiWave12Proofs
