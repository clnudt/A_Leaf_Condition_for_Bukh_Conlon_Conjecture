import LeafCondition.TreeSubtreeAtom
import LeafCondition.PhaseDefs
import LeafCondition.ComponentPartition
import LeafCondition.ForestCount
import LeafCondition.PhaseBasic

/-! # Tree atom bound for a pending component

For a pending component \(C\in\mathrm{components}(I\setminus D)\) (a component
of \(T[D]\)) and a prescribed inner assignment \(\psi\) on \(C\), the inner
tree-homomorphism law has atom mass at most
\[
  \frac{2\kappa^{|C|}}{n\,d^{|C|-1}}.
\]
This is the tree atom input of the component-recovery bound.
-/

namespace LeafCondition

namespace LeafRootedTree

open Finset
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (rt : LeafRootedTree V)

set_option maxHeartbeats 8000000 in
lemma innerLaw_component_atom_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    {D C : Finset V} (hDI : D ⊆ rt.I) (hCI : C ⊆ rt.I)
    (hC : C ∈ rt.components (rt.I \ D))
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (ψ : ↥C → U) :
    (rt.innerLaw B hpos hE).prob
      (Finset.univ.filter (fun x : ↥rt.I → U =>
        (fun c : ↥C => x ⟨c.1, hCI c.2⟩) = ψ))
      ≤ 2 * (κ : ℝ) ^ (Fintype.card ↥C : ℝ) /
          ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card ↥C : ℝ) - 1)) := by
  classical
  let S : Finset ↥rt.I := Finset.univ.filter (fun x : ↥rt.I => x.1 ∈ C)
  have hCtree : (rt.G.induce (C : Set V)).IsTree :=
    ⟨rt.component_connected hC, rt.isTree.isAcyclic.induce _⟩
  let e : ↥(S : Set ↥rt.I) ≃ ↥C :=
    { toFun := fun x =>
        ⟨x.1.1, by
          have hx := x.2
          simpa [S] using hx⟩
      invFun := fun c =>
        ⟨⟨c.1, hCI c.2⟩, by simp [S, c.2]⟩
      left_inv := by
        intro x
        ext
        rfl
      right_inv := by
        intro c
        ext
        rfl }
  let iso : (rt.G.induce (↑rt.I : Set V)).induce (S : Set ↥rt.I) ≃g
      (rt.G.induce (C : Set V)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rfl }
  have hS : ((rt.G.induce (↑rt.I : Set V)).induce (S : Set ↥rt.I)).IsTree :=
    (iso.isTree_iff).mpr hCtree
  let ψ' : ↥(S : Set ↥rt.I) → U := fun x => ψ (e x)
  have hbound := treeHomLaw_subtree_atom_le
    (rt.G.induce (↑rt.I : Set V)) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro x y hxy; exact rt.colour_proper hxy)
    B hpos hE S hS hNr hn hκ1 ψ'
  have hevent : Finset.univ.filter (fun x : ↥rt.I → U =>
        (fun s : ↥(S : Set ↥rt.I) => x s.1) = ψ') =
      Finset.univ.filter (fun x : ↥rt.I → U =>
        (fun c : ↥C => x ⟨c.1, hCI c.2⟩) = ψ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      funext c
      have hs := congrFun h (e.symm c)
      have hE : (e.symm c).1 = (⟨c.1, hCI c.2⟩ : ↥rt.I) := Subtype.ext rfl
      simpa [ψ', hE, e.apply_symm_apply] using hs
    · intro h
      funext s
      have hs := congrFun h (e s)
      have hE : s.1 = (⟨(e s).1, hCI (e s).2⟩ : ↥rt.I) := Subtype.ext rfl
      simpa [ψ', hE] using hs
  have hcard : Fintype.card ↥(S : Set ↥rt.I) = Fintype.card ↥C :=
    Fintype.card_congr e
  change (rt.innerLaw B hpos hE).prob
    (Finset.univ.filter (fun x : ↥rt.I → U =>
      (fun s : ↥(S : Set ↥rt.I) => x s.1) = ψ')) ≤
    2 * (κ : ℝ) ^ (Fintype.card ↥(S : Set ↥rt.I) : ℝ) /
      ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card ↥(S : Set ↥rt.I) : ℝ) - 1))
    at hbound
  rw [hevent, hcard] at hbound
  exact hbound

end LeafRootedTree

end LeafCondition
