import LeafCondition.PhaseBasic
import Mathlib

/-!
# Component choice

The combinatorial lemma behind Lemma 3.3 of the paper: in a tree, two disjoint
connected vertex sets are joined by at most one edge.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma atMostOneEdge_between_connected {H : SimpleGraph W} (hH : H.IsTree)
    {A B : Finset W} (hAconn : (H.induce (A : Set W)).Connected)
    (hBconn : (H.induce (B : Set W)).Connected) (hAB : Disjoint A B)
    {a1 a2 b1 b2 : W} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ B)
    (hb2 : b2 ∈ B) (h1 : H.Adj a1 b1) (h2 : H.Adj a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  classical
  by_contra hneu
  have hnot : ¬ (a1 = a2 ∧ b1 = b2) := hneu
  let fA : (H.induce (A : Set W)) →g H :=
    { toFun := fun x => x.1
      map_rel' := by intro x y hxy; exact hxy }
  let fB : (H.induce (B : Set W)) →g H :=
    { toFun := fun x => x.1
      map_rel' := by intro x y hxy; exact hxy }
  obtain ⟨qA, hqA⟩ := hAconn.exists_isPath ⟨a1, ha1⟩ ⟨a2, ha2⟩
  obtain ⟨qB, hqB⟩ := hBconn.exists_isPath ⟨b2, hb2⟩ ⟨b1, hb1⟩
  let pA : H.Walk a1 a2 := qA.map fA
  let pB : H.Walk b2 b1 := qB.map fB
  let e2 : H.Walk a2 b2 := SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil
  let W : H.Walk a1 b1 := (pA.append e2).append pB
  have pA_supp : ∀ x ∈ pA.support, x ∈ A := by
    intro x hx
    dsimp [pA] at hx
    rw [SimpleGraph.Walk.support_map] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, hyx⟩
    rw [← hyx]
    exact y.2
  have pB_supp : ∀ x ∈ pB.support, x ∈ B := by
    intro x hx
    dsimp [pB] at hx
    rw [SimpleGraph.Walk.support_map] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, hyx⟩
    rw [← hyx]
    exact y.2
  have hEdgeNotMem : s(a1, b1) ∉ W.edges := by
    intro hmem
    dsimp [W, e2] at hmem
    simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_assoc] at hmem
    rcases hmem with hmemA | hmemEq | hmemB
    · have hb1supp : b1 ∈ pA.support :=
        SimpleGraph.Walk.snd_mem_support_of_mem_edges pA hmemA
      exact (Finset.disjoint_left.mp hAB) (pA_supp b1 hb1supp) hb1
    · rcases Sym2.eq_iff.mp hmemEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnot ⟨ha, hb⟩
      · have ha1B : a1 ∈ B := by rw [ha]; exact hb2
        exact (Finset.disjoint_left.mp hAB) ha1 ha1B
    · have ha1supp : a1 ∈ pB.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges pB hmemB
      exact (Finset.disjoint_left.mp hAB) ha1 (pB_supp a1 ha1supp)
  let p0 : H.Walk a1 b1 := SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil
  have hpath0 : p0.IsPath := by
    dsimp [p0]
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨SimpleGraph.Walk.IsPath.nil, by simpa using h1.ne⟩
  have hpathW : (W.toPath : H.Walk a1 b1).IsPath :=
    SimpleGraph.Path.isPath W.toPath
  have hpath_eq : p0 = (W.toPath : H.Walk a1 b1) :=
    (hH.existsUnique_path a1 b1).unique hpath0 hpathW
  have hmem_toPath : s(a1, b1) ∈ (W.toPath : H.Walk a1 b1).edges := by
    rw [← hpath_eq]
    simp [p0, SimpleGraph.Walk.edges_cons]
  exact hEdgeNotMem (SimpleGraph.Walk.edges_toPath_subset_edges W hmem_toPath)

end LeafCondition
