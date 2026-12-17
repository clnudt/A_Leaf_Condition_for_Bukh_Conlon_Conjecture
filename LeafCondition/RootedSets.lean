import LeafCondition.Basic
import LeafCondition.ConnectedI
import LeafCondition.Host
import Mathlib

/-!
# Root and boundary sets

For `S ⊆ I` we set
`R_S = N_T(S) ∩ R` and `B_S = N_{T[I]}(S)`, where the latter is the set of
non-root neighbours outside `S`.  These are the index sets for root records and
boundary records in Section 3 of the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- Roots adjacent to `S`. -/
noncomputable def Rset (S : Finset V) : Finset V :=
  S.biUnion (fun v => nbrsIn rt.G v rt.R)

/-- Non-root vertices outside `S` adjacent to `S` (neighbours in `T[I]`). -/
noncomputable def Bset (S : Finset V) : Finset V :=
  (S.biUnion (fun v => nbrsIn rt.G v rt.I)) \ S

lemma mem_Rset {S : Finset V} {r : V} :
    r ∈ rt.Rset S ↔ r ∈ rt.R ∧ ∃ v ∈ S, rt.G.Adj v r := by
  classical
  unfold Rset
  simp only [Finset.mem_biUnion, mem_nbrsIn]
  constructor
  · rintro ⟨v, hv, hvr, hr⟩
    exact ⟨hr, v, hv, hvr⟩
  · rintro ⟨hr, v, hv, hvr⟩
    exact ⟨v, hv, hvr, hr⟩

lemma Rset_subset_R (S : Finset V) : rt.Rset S ⊆ rt.R := by
  intro r hr
  exact (rt.mem_Rset.mp hr).1

lemma Rset_empty : rt.Rset ∅ = ∅ := by
  classical
  unfold Rset
  simp

lemma Rset_mono {S T : Finset V} (h : S ⊆ T) : rt.Rset S ⊆ rt.Rset T := by
  classical
  intro r hr
  rw [rt.mem_Rset] at hr ⊢
  rcases hr with ⟨hrR, v, hv, hadj⟩
  exact ⟨hrR, v, h hv, hadj⟩

lemma Rset_union (S T : Finset V) : rt.Rset (S ∪ T) = rt.Rset S ∪ rt.Rset T := by
  classical
  ext r
  simp only [Rset, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv | hv, hr⟩
    · exact Or.inl ⟨v, hv, hr⟩
    · exact Or.inr ⟨v, hv, hr⟩
  · rintro (⟨v, hv, hr⟩ | ⟨v, hv, hr⟩)
    · exact ⟨v, Or.inl hv, hr⟩
    · exact ⟨v, Or.inr hv, hr⟩

lemma mem_Bset {S : Finset V} {x : V} :
    x ∈ rt.Bset S ↔ x ∈ rt.I ∧ x ∉ S ∧ ∃ v ∈ S, rt.G.Adj v x := by
  classical
  unfold Bset
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, mem_nbrsIn]
  constructor
  · rintro ⟨⟨v, hv, hxv, hxI⟩, hxS⟩
    exact ⟨hxI, hxS, v, hv, hxv⟩
  · rintro ⟨hxI, hxS, v, hv, hxv⟩
    exact ⟨⟨v, hv, hxv, hxI⟩, hxS⟩

lemma Bset_subset_I (S : Finset V) : rt.Bset S ⊆ rt.I := by
  intro x hx
  exact (rt.mem_Bset.mp hx).1

lemma Bset_disjoint (S : Finset V) : Disjoint (rt.Bset S) S := by
  rw [Finset.disjoint_left]
  intro x hx hxS
  exact (rt.mem_Bset.mp hx).2.1 hxS

lemma Bset_empty : rt.Bset ∅ = ∅ := by
  classical
  unfold Bset
  simp

lemma Rset_I_eq : rt.Rset rt.I = rt.R := by
  apply Finset.Subset.antisymm
  · exact rt.Rset_subset_R _
  · intro r hr
    obtain ⟨n, hrn, _⟩ := rt.exists_unique_root_nbr hr
    have hnI : n ∈ rt.I := by
      rw [mem_I]
      intro hnR
      exact rt.R_independent hr hnR hrn
    rw [rt.mem_Rset]
    exact ⟨hr, n, hnI, hrn.symm⟩

/-- The induced tree `T[I]`, with its bipartition inherited from `T`. -/
noncomputable def innerTree (rt : LeafRootedTree V) : BipartiteTree ↥(rt.I : Set V) where
  G := rt.G.induce (rt.I : Set V)
  isTree := rt.isTree_induce_I
  colour := fun x => rt.colour x.1
  proper := fun h => rt.colour_proper h

end LeafRootedTree

end LeafCondition
