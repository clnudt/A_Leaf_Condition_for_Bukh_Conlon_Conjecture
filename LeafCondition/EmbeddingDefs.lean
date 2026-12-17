import LeafCondition.Regular
import Mathlib

/-! # Basic definitions for the embedding proposition

This file defines class-preserving copies of rooted blow-ups.  The proposition
itself is proved in `LeafCondition.Embedding`.  Keeping the definitions separate breaks
the import cycle between the phase machinery and the embedding statement.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

/-- The bipartition of the `k`-fold rooted blow-up induced by the bipartition of
the rooted tree. -/
noncomputable def blowupColour (rt : LeafRootedTree V) (k : ℕ) :
    rt.BlowupVertex k → Bool
  | Sum.inl r => rt.colour r.1
  | Sum.inr p => rt.colour p.2.1

end LeafRootedTree

variable {W : Type u} [Fintype W] [DecidableEq W]

/-- There is a class-preserving copy of `T_R^k` in the bipartite host `B`. -/
def HasClassPreservingCopy (rt : LeafRootedTree V) (k : ℕ) (B : BipartiteHost W) : Prop :=
  ∃ φ : rt.BlowupVertex k → W,
    Function.Injective φ ∧
    (∀ {x y : rt.BlowupVertex k}, (rt.blowup k).Adj x y → B.G.Adj (φ x) (φ y)) ∧
    (∀ x : rt.BlowupVertex k, B.colour (φ x) = rt.blowupColour k x)

/-- A class-preserving copy inside a subgraph gives a copy in the ambient graph. -/
lemma HasClassPreservingCopy.isContained {U : Type*} (rt : LeafRootedTree V) (k : ℕ)
    {B : BipartiteHost W} {G : SimpleGraph U} (ι : W ↪ U)
    (hι : ∀ x y : W, B.G.Adj x y → G.Adj (ι x) (ι y))
    (hcopy : HasClassPreservingCopy rt k B) :
    SimpleGraph.IsContained (rt.blowup k) G := by
  rcases hcopy with ⟨φ, hφinj, hφhom, _⟩
  refine ⟨⟨?_, ?_⟩⟩
  · exact
      { toFun := fun x => ι (φ x)
        map_rel' := by
          intro x y hxy
          exact hι _ _ (hφhom hxy) }
  · intro x y hxy
    exact hφinj (ι.injective hxy)

/-- Every rooted tree has an edge between a root and an inner vertex. -/
lemma exists_root_adj_inner (rt : LeafRootedTree V) :
    ∃ (r : rt.Root) (y : rt.Inner), rt.G.Adj r.1 y.1 := by
  classical
  obtain ⟨r0, hr0⟩ := rt.R_nonempty
  obtain ⟨y0, hy0⟩ := rt.I_nonempty
  change y0 ∈ rt.I at hy0
  rcases rt.isTree.connected r0 y0 with ⟨p⟩
  have hcut : ∀ {a b : V} (p : rt.G.Walk a b), a ∈ rt.R → b ∈ rt.I →
      ∃ x y : V, x ∈ rt.R ∧ y ∈ rt.I ∧ rt.G.Adj x y := by
    intro a b p
    refine SimpleGraph.Walk.rec
      (motive := fun a b p => a ∈ rt.R → b ∈ rt.I →
        ∃ x y : V, x ∈ rt.R ∧ y ∈ rt.I ∧ rt.G.Adj x y) ?_ ?_ p
    · intro u ha hb
      have hnot : u ∉ rt.R := (Finset.mem_sdiff.mp hb).2
      exact (hnot ha).elim
    · intro u v w h p ih ha hb
      by_cases hv : v ∈ rt.I
      · exact ⟨u, v, ha, hv, h⟩
      · have hvR : v ∈ rt.R := by
          by_contra hvR
          exact hv (by simp [LeafRootedTree.I, hvR])
        exact ih hvR hb
  obtain ⟨x, y, hxR, hyI, hxy⟩ := hcut p hr0 hy0
  exact ⟨⟨x, hxR⟩, ⟨y, hyI⟩, hxy⟩

end LeafCondition
