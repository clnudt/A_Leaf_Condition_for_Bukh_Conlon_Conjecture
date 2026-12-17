import LeafCondition.Basic
import Mathlib

/-!
# Bipartite hosts and trees

The paper fixes a class correspondence between the bipartition of a tree and
the bipartition of the host.  We encode bipartitions by `Bool`-valued proper
colourings.  Swapping both colours does not change any statement, and fixing
the correspondence to be the identity is no loss of generality: a different
correspondence is obtained by flipping the host colouring.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite bipartite host graph, with a fixed proper two-colouring. -/
structure BipartiteHost (V : Type*) [Fintype V] [DecidableEq V] where
  /-- the underlying graph -/
  G : SimpleGraph V
  /-- the bipartition -/
  colour : V → Bool
  /-- every edge joins different classes -/
  proper : ∀ {u v : V}, G.Adj u v → colour u ≠ colour v

/-- A finite bipartite tree, with a fixed proper two-colouring. -/
structure BipartiteTree (V : Type*) [Fintype V] [DecidableEq V] where
  /-- the underlying graph -/
  G : SimpleGraph V
  /-- it is a tree -/
  isTree : G.IsTree
  /-- the bipartition -/
  colour : V → Bool
  /-- every edge joins different classes -/
  proper : ∀ {u v : V}, G.Adj u v → colour u ≠ colour v

namespace LeafRootedTree

/-- The leaf-rooted tree as a bipartite tree. -/
noncomputable def toBipartiteTree (rt : LeafRootedTree V) : BipartiteTree V where
  G := rt.G
  isTree := rt.isTree
  colour := rt.colour
  proper := fun h => rt.colour_proper h

end LeafRootedTree

namespace BipartiteHost

variable (h : BipartiteHost V)

/-- One class of the fixed bipartition. -/
def classSet (b : Bool) : Set V := {v | h.colour v = b}

lemma classSet_false_union_true :
    h.classSet false ∪ h.classSet true = Set.univ := by
  ext v
  cases hv : h.colour v <;> simp [classSet, hv]

lemma disjoint_classSet :
    Disjoint (h.classSet false) (h.classSet true) := by
  rw [Set.disjoint_left]
  intro v hv hv'
  simp [classSet] at hv hv'
  rw [hv] at hv'
  exact Bool.noConfusion hv'

/-- The class opposite to a given vertex. -/
lemma adj_class_other {u v : V} (huv : h.G.Adj u v) :
    h.colour v = !h.colour u := by
  have hne := h.proper huv
  cases hu : h.colour u <;> cases hv : h.colour v <;> simp_all

/-- The sum of degrees over one colour class equals the number of edges. -/
lemma sum_deg_class (b : Bool) :
    (∑ v ∈ Finset.univ.filter (fun v => h.colour v = b), deg h.G v) = ecard h.G := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => h.colour v = b)
  let T : Finset V := Finset.univ.filter (fun v => h.colour v = !b)
  have hS : ∀ v, v ∈ S ↔ h.colour v = b := by
    intro v; simp [S]
  have hT : ∀ v, v ∈ T ↔ h.colour v = !b := by
    intro v; simp [T]
  have hST : S ∪ T = Finset.univ := by
    ext v
    simp only [Finset.mem_union, hS, hT, Finset.mem_univ, iff_true]
    cases hv : h.colour v <;> simp [hv]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have h1 := (hS v).mp hv
    have h2 := (hT v).mp hv'
    rw [h1] at h2
    cases b <;> simp at h2
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ h.G.Adj u v := by
    intro u hu v hv huv
    have h1 := (hS u).mp hu
    have h2 := (hS v).mp hv
    exact h.proper huv (by rw [h1, h2])
  have hsum_comm : (∑ v ∈ S, (nbrsIn h.G v Finset.univ).card) =
      ∑ u ∈ Finset.univ, (nbrsIn h.G u S).card := by
    simpa using sum_nbrsIn_comm h.G S Finset.univ
  have hsumS : (∑ v ∈ S, deg h.G v) =
      ∑ u ∈ Finset.univ, (nbrsIn h.G u S).card := by
    calc
      (∑ v ∈ S, deg h.G v) = ∑ v ∈ S, (nbrsIn h.G v Finset.univ).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [deg, nbrsIn]
      _ = ∑ u ∈ Finset.univ, (nbrsIn h.G u S).card := hsum_comm
  have hzero : (∑ u ∈ S, (nbrsIn h.G u S).card) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    exact card_nbrsIn_eq_zero_of_indep h.G hS_indep hu
  have hTsum : (∑ u ∈ T, (nbrsIn h.G u S).card) = ∑ u ∈ T, deg h.G u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have huT : h.colour u = !b := (hT u).mp hu
    have heq : nbrsIn h.G u S = nbrs h.G u := by
      ext w
      rw [mem_nbrsIn, mem_nbrs]
      constructor
      · rintro ⟨hw, _⟩; exact hw
      · intro hw
        refine ⟨hw, ?_⟩
        have hne : h.colour u ≠ h.colour w := h.proper hw
        rw [huT] at hne
        have : h.colour w = b := by
          cases hw' : h.colour w <;> cases b <;> simp_all
        exact (hS w).mpr this
    rw [heq]
    simp [deg]
  have hsumT : (∑ u ∈ T, (nbrsIn h.G u S).card) = ∑ u ∈ T, deg h.G u := hTsum
  have hEqST : (∑ v ∈ S, deg h.G v) = ∑ v ∈ T, deg h.G v := by
    calc
      (∑ v ∈ S, deg h.G v) = ∑ u ∈ Finset.univ, (nbrsIn h.G u S).card := hsumS
      _ = ∑ u ∈ S, (nbrsIn h.G u S).card + ∑ u ∈ T, (nbrsIn h.G u S).card := by
            rw [← Finset.sum_union hdisj]
            congr 1
            rw [hST]
      _ = 0 + ∑ u ∈ T, (nbrsIn h.G u S).card := by rw [hzero]
      _ = ∑ u ∈ T, deg h.G u := by rw [hsumT, zero_add]
  have htotal : (∑ v ∈ S, deg h.G v) + (∑ v ∈ T, deg h.G v) = 2 * ecard h.G := by
    rw [← Finset.sum_union hdisj, hST]
    exact sum_deg_eq_two_mul_ecard h.G
  have h2 : 2 * (∑ v ∈ S, deg h.G v) = 2 * ecard h.G := by
    linarith [htotal, hEqST]
  have hmain : (∑ v ∈ S, deg h.G v) = ecard h.G := by omega
  simpa [S] using hmain

end BipartiteHost

end LeafCondition
