import LeafCondition.Basic
import Mathlib

/-!
# The induced tree on the non-root vertices

This file proves that `T[I]` is connected (hence a tree) and gathers the basic
walk facts used in the random-tree-homomorphism construction.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma not_mem_I_iff {v : V} : v ∉ rt.I ↔ v ∈ rt.R := by
  rw [mem_I, not_not]

/-- The unique neighbour of a root. -/
lemma exists_unique_root_nbr {x : V} (hx : x ∈ rt.R) :
    ∃ n : V, rt.G.Adj x n ∧ ∀ y : V, rt.G.Adj x y → y = n := by
  classical
  have h : deg rt.G x = 1 := (rt.roots_iff_deg_one x).mp hx
  have hcard : (nbrs rt.G x).card = 1 := h
  have hdeg : rt.G.degree x = 1 := by
    have := nbrs_card_eq_degree rt.G x
    rw [hcard] at this
    exact this.symm
  exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg

/-- A path between two non-root vertices stays inside `I`. -/
lemma support_subset_I {u v : V} (hu : u ∈ rt.I) (hv : v ∈ rt.I)
    {p : rt.G.Walk u v} (hp : p.IsPath) : ∀ x ∈ p.support, x ∈ (rt.I : Set V) := by
  classical
  intro x hx
  by_contra hxI
  have hxR : x ∈ rt.R := by
    rw [← rt.not_mem_I_iff]
    exact hxI
  obtain ⟨n, hnadj, hnuniq⟩ := rt.exists_unique_root_nbr hxR
  obtain ⟨i, hxi, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    rw [SimpleGraph.Walk.getVert_zero] at hxi
    exact hxI (hxi ▸ hu)
  · rcases lt_or_eq_of_le hi_le with hlt | heq
    · have h1 : rt.G.Adj (p.getVert (i - 1)) x := by
        have := p.adj_getVert_succ (i := i - 1) (by omega)
        rwa [Nat.sub_add_cancel hi0, hxi] at this
      have h2 : rt.G.Adj x (p.getVert (i + 1)) := by
        have := p.adj_getVert_succ (i := i) hlt
        rwa [hxi] at this
      have hprev : p.getVert (i - 1) = n := hnuniq _ h1.symm
      have hnext : p.getVert (i + 1) = n := hnuniq _ h2
      have heq : p.getVert (i - 1) = p.getVert (i + 1) := by rw [hprev, hnext]
      have hinj := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
        (show i + 1 ≤ p.length by omega) heq
      omega
    · have hvx : p.getVert p.length = v := SimpleGraph.Walk.getVert_length p
      rw [← heq, hxi] at hvx
      exact hxI (hvx ▸ hv)

lemma nbrsIn_I_of_root {v : V} (hv : v ∈ rt.R) :
    nbrsIn rt.G v rt.I = nbrs rt.G v := by
  classical
  ext u
  rw [mem_nbrsIn, mem_nbrs]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    refine ⟨h, ?_⟩
    rw [mem_I]
    intro huR
    exact rt.R_independent huR hv h.symm

lemma card_nbrsIn_I_of_root {v : V} (hv : v ∈ rt.R) :
    (nbrsIn rt.G v rt.I).card = 1 := by
  rw [rt.nbrsIn_I_of_root hv]
  exact (rt.roots_iff_deg_one v).mp hv

/-- `T[I]` is connected. -/
lemma preconnected_induce_I : (rt.G.induce (↑rt.I : Set V)).Preconnected := by
  classical
  intro u v
  obtain ⟨p, hp⟩ := rt.isTree.connected.exists_isPath u.1 v.1
  exact ⟨SimpleGraph.Walk.induce (↑rt.I : Set V) p (rt.support_subset_I u.2 v.2 hp)⟩

/-- `T[I]` is a tree. -/
lemma isTree_induce_I : (rt.G.induce (↑rt.I : Set V)).IsTree := by
  classical
  haveI : Nonempty ↑(rt.I : Set V) := rt.I_nonempty.to_subtype
  exact ⟨⟨rt.preconnected_induce_I⟩, rt.isTree.isAcyclic.induce _⟩

end LeafRootedTree

end LeafCondition
