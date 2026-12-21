import LeafCondition.Basic
import LeafCondition.TreeSplit
import Mathlib

/-!
# Branch geometry

Basic tree facts used to split `T[I]` at a vertex and to show that a component
and its boundary lie on the same side of a branch.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A walk from a vertex in `C` to a vertex outside `C` uses an edge crossing
the cut. -/
lemma Walk.exists_adj_of_mem_not_mem {G : SimpleGraph W} {C : Set W}
    {u v : W} (p : G.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a ∈ C, ∃ b ∉ C, G.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u m w h q ih =>
      by_cases hm : m ∈ C
      · obtain ⟨a, ha, b, hb, hadj, hap, hbp⟩ := ih hm hv
        refine ⟨a, ha, b, hb, hadj, ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem u hap
        · rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem u hbp
      · refine ⟨u, hu, m, hm, h, ?_, ?_⟩
        · exact SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons h q)
        · rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem u q.start_mem_support

/-- In a tree, a vertex has at most one neighbour in a connected set not
containing it. -/
lemma IsTree.atMostOneAdjacentOfConnected {H : SimpleGraph W} (hH : H.IsTree)
    {A : Finset W} (hAconn : (H.induce (A : Set W)).Connected)
    {v : W} (hvA : v ∉ A) :
    ∀ a ∈ A, ∀ b ∈ A, H.Adj v a → H.Adj v b → a = b := by
  classical
  intro a ha b hb hva hvb
  by_contra hne
  obtain ⟨q, hq⟩ := hAconn.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let f : (H.induce (A : Set W)) →g H :=
    { toFun := fun x => x.1
      map_rel' := by intro x y hxy; exact hxy }
  let pA : H.Walk a b := q.map f
  have hpA : pA.IsPath := hq.map (f := f) Subtype.val_injective
  let p2 : H.Walk a b :=
    SimpleGraph.Walk.cons hva.symm (SimpleGraph.Walk.cons hvb SimpleGraph.Walk.nil)
  have hp2 : p2.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simpa using hvb.ne⟩
    · simp [hva.ne', hne]
  have hp_eq : pA = p2 := (hH.existsUnique_path a b).unique hpA hp2
  have hv_mem_p2 : v ∈ p2.support := by
    simp [p2]
  have hv_not_mem_pA : v ∉ pA.support := by
    intro hmem
    rw [SimpleGraph.Walk.support_map] at hmem
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
    have hzv : z.1 = v := hz
    exact hvA (hzv ▸ z.2)
  exact hv_not_mem_pA (hp_eq ▸ hv_mem_p2)

/-- Inserting a vertex adjacent to a connected set into the induced graph keeps
it connected. -/
lemma connected_induce_insert {H : SimpleGraph W} {A : Finset W} {v y : W}
    (hAconn : (H.induce (A : Set W)).Connected)
    (hvA : v ∉ A) (hyA : y ∈ A) (hvy : H.Adj v y) :
    (H.induce (insert v (A : Set W))).Connected := by
  classical
  let H1 := H.induce (insert v (A : Set W))
  let v1 : ↥(insert v (A : Set W)) := ⟨v, by simp⟩
  let yA : ↥(A : Set W) := ⟨y, hyA⟩
  let incl : (H.induce (A : Set W)) →g H1 :=
    { toFun := fun x => ⟨x.1, Or.inr x.2⟩
      map_rel' := by intro x y hxy; exact hxy }
  let y1 : ↥(insert v (A : Set W)) := incl yA
  have h_edge : H1.Adj y1 v1 := by
    simpa [H1, y1, v1, incl, yA] using hvy.symm
  have reach : ∀ x : ↥(insert v (A : Set W)), H1.Reachable x v1 := by
    intro x
    by_cases hxv : x.1 = v
    · have hx_eq : x = v1 := Subtype.ext hxv
      exact ⟨(SimpleGraph.Walk.nil : H1.Walk v1 v1).copy hx_eq.symm rfl⟩
    · have hxA : x.1 ∈ A := by
        rcases Set.mem_insert_iff.mp x.2 with h | h
        · exact absurd h hxv
        · exact h
      let xA : ↥(A : Set W) := ⟨x.1, hxA⟩
      obtain ⟨q⟩ := hAconn.preconnected xA yA
      let p1 : H1.Walk (incl xA) y1 := q.map incl
      let p2 : H1.Walk (incl xA) v1 := p1.concat h_edge
      have hx_eq : incl xA = x := Subtype.ext rfl
      exact ⟨p2.copy hx_eq rfl⟩
  refine { preconnected := ?_, nonempty := ⟨v1⟩ }
  intro p q
  obtain ⟨wp⟩ := reach p
  obtain ⟨wq⟩ := reach q
  exact ⟨wp.append wq.reverse⟩

end LeafCondition
