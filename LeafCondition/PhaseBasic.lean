import LeafCondition.RootedSets
import LeafCondition.ProbExtra
import Mathlib

/-!
# Basic objects for the phase argument

This file collects the component bookkeeping and the local-embedding predicate
used in Section 3 of the paper.  The full phase law is constructed later.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- `J` is a connected component of `T[I \ D]`. -/
def IsComponent (D J : Finset V) : Prop :=
  J ⊆ rt.I \ D ∧ J.Nonempty ∧
    (rt.G.induce (J : Set V)).Connected ∧
    ∀ v ∈ rt.I \ D, v ∉ J → ∀ u ∈ J, ¬ rt.G.Adj v u

/-- The finite set of connected components of `T[I \ D]`. -/
noncomputable def components (D : Finset V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun J : Finset V => rt.IsComponent D J)

lemma mem_components_iff {D J : Finset V} :
    J ∈ rt.components D ↔ rt.IsComponent D J := by
  classical
  simp [components]

lemma component_subset_I_sdiff {D J : Finset V} (hJ : J ∈ rt.components D) :
    J ⊆ rt.I \ D :=
  (rt.mem_components_iff.mp hJ).1

lemma component_nonempty {D J : Finset V} (hJ : J ∈ rt.components D) :
    J.Nonempty :=
  (rt.mem_components_iff.mp hJ).2.1

lemma component_connected {D J : Finset V} (hJ : J ∈ rt.components D) :
    (rt.G.induce (J : Set V)).Connected :=
  (rt.mem_components_iff.mp hJ).2.2.1

lemma component_no_cross {D J : Finset V} (hJ : J ∈ rt.components D)
    {v : V} (hv : v ∈ rt.I \ D) (hvJ : v ∉ J) {u : V} (hu : u ∈ J) :
    ¬ rt.G.Adj v u :=
  (rt.mem_components_iff.mp hJ).2.2.2 v hv hvJ u hu

lemma component_Bset_subset_D {D J : Finset V} (hJ : J ∈ rt.components D) :
    rt.Bset J ⊆ D := by
  intro b hb
  have hbI : b ∈ rt.I := (rt.mem_Bset.mp hb).1
  have hbJ : b ∉ J := (rt.mem_Bset.mp hb).2.1
  by_contra hbD
  have hbID : b ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨hbI, hbD⟩
  obtain ⟨v, hvJ, hvadj⟩ := (rt.mem_Bset.mp hb).2.2
  exact (rt.component_no_cross hJ hbID hbJ hvJ) hvadj.symm

/-- The local data of a component: the images of its non-root vertices, its
roots, and its boundary vertices. -/
noncomputable abbrev LocalData (J : Finset V) : Type _ :=
  (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)

/-- A root-kernel distribution on root records, depending on the non-root
images of the component. -/
noncomputable def RootKernel (J : Finset V) : Type _ :=
  (↥J → U) → FinProb (↥(rt.Rset J) → U)

variable {rt}

/-- The local data as a single function on the disjoint union of the component,
its roots, and its boundary. -/
def localFun {J : Finset V} (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    (↥J ⊕ (↥(rt.Rset J) ⊕ ↥(rt.Bset J))) → U :=
  fun z =>
    match z with
    | Sum.inl v => xJ v
    | Sum.inr (Sum.inl r) => wJ r
    | Sum.inr (Sum.inr b) => xB b

/-- The corresponding vertex of `T`. -/
def localVertex {J : Finset V} (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    (↥J ⊕ (↥(rt.Rset J) ⊕ ↥(rt.Bset J))) → V :=
  fun z =>
    match z with
    | Sum.inl v => v.1
    | Sum.inr (Sum.inl r) => r.1
    | Sum.inr (Sum.inr b) => b.1

/-- The support predicate for a component weight: the local data is a
class-preserving embedding of the induced tree on `J ∪ R_J ∪ B_J`. -/
def IsLocalEmbedding (B : BipartiteHost U) {J : Finset V}
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) : Prop :=
  Function.Injective (rt.localFun xJ wJ xB) ∧
    (∀ u v : (↥J ⊕ (↥(rt.Rset J) ⊕ ↥(rt.Bset J))),
      rt.G.Adj (rt.localVertex xJ wJ xB u) (rt.localVertex xJ wJ xB v) →
        B.G.Adj (rt.localFun xJ wJ xB u) (rt.localFun xJ wJ xB v)) ∧
    ∀ u, B.colour (rt.localFun xJ wJ xB u) =
      rt.colour (rt.localVertex xJ wJ xB u)

lemma IsLocalEmbedding.injective {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) : Function.Injective xJ := by
  intro u v huv
  have hfun : rt.localFun xJ wJ xB (Sum.inl u) = rt.localFun xJ wJ xB (Sum.inl v) := by
    change xJ u = xJ v
    exact huv
  exact Sum.inl.inj (h.1 hfun)

end LeafRootedTree

end LeafCondition
