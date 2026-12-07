import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Lattice.Nat

/-!
# JSP-000661 (Erdős Problem #804) — Core Definitions

Formal definitions for Erdős Problem #804 (Alon–Sudakov 2007, *On graphs with subgraphs having
large independence numbers*, J. Graph Theory 56(2), 149–157):
- `HasLocalIndependence G m t`: every `m`-vertex induced subgraph of `G` contains an independent
  set of size at least `t`.
- `f m n`: the largest guaranteed independence number over all `n`-vertex graphs satisfying
  `HasLocalIndependence G m ⌈Real.log n⌉₊`.
-/

namespace Erdos804

open Real

/-- A graph `G` on `Fin n` has `(m, t)`-local independence if every `m`-vertex subset `S`
contains an independent set of size at least `t`. -/
def HasLocalIndependence {n : ℕ} (G : SimpleGraph (Fin n)) (m t : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m → ∃ I ⊆ S, t ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))

/-- `f m n` is the minimum independence number among all graphs on `Fin n` in which every
induced subgraph on `m` vertices contains an independent set of size at least `⌈Real.log n⌉₊`. -/
noncomputable def f (m n : ℕ) : ℕ :=
  sInf {k | ∃ G : SimpleGraph (Fin n), HasLocalIndependence G m ⌈Real.log n⌉₊ ∧ G.indepNum = k}

/-- Every `m`-subset contains an independent set of exact size `t` whenever `G` satisfies
`HasLocalIndependence G m t`. -/
lemma HasLocalIndependence.exists_exact {n m t : ℕ} {G : SimpleGraph (Fin n)}
    (hG : HasLocalIndependence G m t) {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ I ⊆ S, I.card = t ∧ G.IsIndepSet (I : Set (Fin n)) := by
  obtain ⟨I, hIS, htI, hI⟩ := hG S hS
  obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq htI
  refine ⟨J, hJI.trans hIS, hJc, ?_⟩
  intro u hu v hv huv
  exact hI (hJI hu) (hJI hv) huv

/-- The empty graph `⊥` satisfies `HasLocalIndependence ⊥ m t` whenever `t ≤ m`. -/
lemma hasLocalIndependence_bot {n m t : ℕ} (htm : t ≤ m) :
    HasLocalIndependence (⊥ : SimpleGraph (Fin n)) m t := by
  intro S hS
  refine ⟨S, Finset.Subset.rfl, hS ▸ htm, ?_⟩
  intro u _ v _ _
  simp

/-- If `⌈Real.log n⌉₊ ≤ m`, then the defining set of `f m n` is nonempty. -/
lemma f_set_nonempty {m n : ℕ} (hm : ⌈Real.log n⌉₊ ≤ m) :
    {k | ∃ G : SimpleGraph (Fin n),
      HasLocalIndependence G m ⌈Real.log n⌉₊ ∧ G.indepNum = k}.Nonempty :=
  ⟨(⊥ : SimpleGraph (Fin n)).indepNum, ⊥, hasLocalIndependence_bot hm, rfl⟩

/-- Lower bound criterion for `f m n`: if `⌈Real.log n⌉₊ ≤ m` and every graph with
`(m, ⌈Real.log n⌉₊)`-local independence has an independent set of size at least `B`,
then `B ≤ f m n`. -/
lemma le_f_of_forall {m n B : ℕ} (hm : ⌈Real.log n⌉₊ ≤ m)
    (h : ∀ G : SimpleGraph (Fin n), HasLocalIndependence G m ⌈Real.log n⌉₊ →
      ∃ I : Finset (Fin n), B ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))) :
    B ≤ f m n := by
  apply le_csInf (f_set_nonempty hm)
  rintro k ⟨G, hG, rfl⟩
  obtain ⟨I, hBI, hI⟩ := h G hG
  exact hBI.trans hI.card_le_indepNum

/-- Upper bound criterion for `f m n`: if there exists a graph `G` with `(m, ⌈Real.log n⌉₊)`-local
independence whose independent sets all have size at most `B`, then `f m n ≤ B`. -/
lemma f_le_of_exists {m n B : ℕ}
    (h : ∃ G : SimpleGraph (Fin n), HasLocalIndependence G m ⌈Real.log n⌉₊ ∧
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card ≤ B) :
    f m n ≤ B := by
  obtain ⟨G, hG, hB⟩ := h
  have hle : G.indepNum ≤ B := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact hB I hI.isIndepSet
  have hmem : G.indepNum ∈ {k | ∃ G' : SimpleGraph (Fin n),
      HasLocalIndependence G' m ⌈Real.log n⌉₊ ∧ G'.indepNum = k} := ⟨G, hG, rfl⟩
  exact (Nat.sInf_le hmem).trans hle

end Erdos804
