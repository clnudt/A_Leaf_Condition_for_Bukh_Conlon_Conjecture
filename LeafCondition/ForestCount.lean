import LeafCondition.ComponentChoice
import LeafCondition.ComponentPartition
import LeafCondition.BranchGeometry
import LeafCondition.TreeAtom
import Mathlib

/-!
# Counting edges in induced subtrees

The forest formula for the induced subgraphs of `T[I]`, in terms of
`rt.components`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The induced subgraph on `I \ D`. -/
noncomputable abbrev induceID (D : Finset V) : SimpleGraph ↥(rt.I \ D) :=
  rt.G.induce ((rt.I \ D : Finset V) : Set V)

/-- The edges of `T` whose two endpoints lie in `D`. -/
noncomputable def edgeFinsetIn (t : LeafRootedTree V) (D : Finset V) : Finset (Sym2 V) := by
  classical
  exact t.G.edgeFinset.filter (fun e => e.toFinset ⊆ D)

lemma card_edgeFinsetIn (D : Finset V) :
    (rt.edgeFinsetIn D).card = ecard (rt.G.induce (D : Set V)) := by
  classical
  exact SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := rt.G) D

lemma mem_edgeFinsetIn {D : Finset V} {e : Sym2 V} :
    e ∈ rt.edgeFinsetIn D ↔ e ∈ rt.G.edgeFinset ∧ e.toFinset ⊆ D := by
  classical
  unfold edgeFinsetIn
  rw [Finset.mem_filter]

lemma disjoint_edgeFinsetIn_sdiff (D : Finset V) :
    Disjoint (rt.edgeFinsetIn D) (rt.edgeFinsetIn (rt.I \ D)) := by
  classical
  rw [Finset.disjoint_left]
  intro e heD heID
  unfold edgeFinsetIn at heD heID
  rw [Finset.mem_filter] at heD heID
  have hsub : e.toFinset ⊆ (∅ : Finset V) := by
    intro x hx
    have hxD : x ∈ D := heD.2 hx
    have hxnotD : x ∉ D := (Finset.mem_sdiff.mp (heID.2 hx)).2
    exact (hxnotD hxD).elim
  have hcard : e.toFinset.card = 2 := by
    exact SimpleGraph.card_toFinset_mem_edgeFinset (G := rt.G) ⟨e, heD.1⟩
  have hpos : 0 < e.toFinset.card := by omega
  have hne : e.toFinset.Nonempty := Finset.card_pos.mp hpos
  obtain ⟨x, hx⟩ := hne
  have hxempty : x ∈ (∅ : Finset V) := hsub hx
  simpa using hxempty

lemma union_edgeFinsetIn_subset {D : Finset V} (hDI : D ⊆ rt.I) :
    rt.edgeFinsetIn D ∪ rt.edgeFinsetIn (rt.I \ D) ⊆ rt.edgeFinsetIn rt.I := by
  classical
  intro e he
  rw [Finset.mem_union] at he
  rcases he with heD | heID
  · unfold edgeFinsetIn at heD ⊢
    rw [Finset.mem_filter] at heD ⊢
    exact ⟨heD.1, heD.2.trans hDI⟩
  · unfold edgeFinsetIn at heID ⊢
    rw [Finset.mem_filter] at heID ⊢
    exact ⟨heID.1, heID.2.trans Finset.sdiff_subset⟩

lemma card_union_edgeFinsetIn (D : Finset V) :
    (rt.edgeFinsetIn D ∪ rt.edgeFinsetIn (rt.I \ D)).card =
      (rt.edgeFinsetIn D).card + (rt.edgeFinsetIn (rt.I \ D)).card :=
  Finset.card_union_of_disjoint (rt.disjoint_edgeFinsetIn_sdiff D)

lemma ecard_induce_I_eq_add {D : Finset V} (hDI : D ⊆ rt.I) :
    ecard (rt.G.induce (rt.I : Set V)) =
      ecard (rt.G.induce (D : Set V)) +
        ecard (rt.G.induce ((rt.I \ D : Finset V) : Set V)) +
        ((rt.edgeFinsetIn rt.I) \
          (rt.edgeFinsetIn D ∪ rt.edgeFinsetIn (rt.I \ D))).card := by
  classical
  have hsub := rt.union_edgeFinsetIn_subset hDI
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have hB := rt.card_union_edgeFinsetIn D
  have hEI := rt.card_edgeFinsetIn rt.I
  have hED := rt.card_edgeFinsetIn D
  have hEID := rt.card_edgeFinsetIn (rt.I \ D)
  rw [hB, hEI, hED, hEID] at hsplit
  omega

lemma sdiff_sdiff_eq_of_subset {D : Finset V} (hDI : D ⊆ rt.I) :
    rt.I \ (rt.I \ D) = D := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxI, hxnot⟩ := hx
    by_contra hxD
    exact hxnot (by
      rw [Finset.mem_sdiff]
      exact ⟨hxI, hxD⟩)
  · intro hxD
    rw [Finset.mem_sdiff]
    refine ⟨hDI hxD, ?_⟩
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 hxD

lemma component_reachable_in_induceID {D J : Finset V} (hJ : J ∈ rt.components D)
    {v w : V} (hv : v ∈ J) (hw : w ∈ J) :
    (rt.induceID D).Reachable
      ⟨v, rt.component_subset_I_sdiff hJ hv⟩
      ⟨w, rt.component_subset_I_sdiff hJ hw⟩ := by
  classical
  obtain ⟨p, hp⟩ := rt.exists_walk_of_component hJ hv hw
  have hmem : ∀ x ∈ p.support, x ∈ ((rt.I \ D : Finset V) : Set V) := by
    intro x hx
    exact rt.component_subset_I_sdiff hJ (hp x hx)
  let q := p.induce ((rt.I \ D : Finset V) : Set V) hmem
  exact q.reachable

noncomputable def componentToCC (D : Finset V) (J : ↥(rt.components D)) :
    (rt.induceID D).ConnectedComponent :=
  let v : V := (rt.component_nonempty J.2).choose
  have hv : v ∈ J.1 := (rt.component_nonempty J.2).choose_spec
  (rt.induceID D).connectedComponentMk
    ⟨v, rt.component_subset_I_sdiff J.2 hv⟩

lemma mem_component_of_reachable_in_induceID {D J : Finset V}
    (hJ : J ∈ rt.components D) {v w : V} (hv : v ∈ J) (hw : w ∈ rt.I \ D)
    (hreach : (rt.induceID D).Reachable
      ⟨v, rt.component_subset_I_sdiff hJ hv⟩ ⟨w, hw⟩) :
    w ∈ J := by
  classical
  by_contra hwJ
  obtain ⟨p⟩ := hreach
  let fH : rt.induceID D →g rt.G :=
    { toFun := fun x => x.1
      map_rel' := by intro x y hxy; exact hxy }
  let q : rt.G.Walk v w := p.map fH
  have hqsupp : ∀ z ∈ q.support, z ∈ ((rt.I \ D : Finset V) : Set V) := by
    intro z hz
    dsimp [q] at hz
    rw [SimpleGraph.Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨y, hy, hyz⟩
    rw [← hyz]
    exact y.2
  obtain ⟨a, haJ, b, hbJ, hab, hap, hbp⟩ :=
    Walk.exists_adj_of_mem_not_mem q (by simpa using hv) hwJ
  have hbID : b ∈ rt.I \ D := hqsupp b hbp
  exact (rt.component_no_cross hJ hbID hbJ haJ hab.symm)

lemma componentToCC_eq (D : Finset V) (J : ↥(rt.components D)) {v : V} (hv : v ∈ J.1) :
    rt.componentToCC D J = (rt.induceID D).connectedComponentMk
      ⟨v, rt.component_subset_I_sdiff J.2 hv⟩ := by
  classical
  dsimp [componentToCC]
  have hv' : (rt.component_nonempty J.2).choose ∈ J.1 :=
    (rt.component_nonempty J.2).choose_spec
  rw [SimpleGraph.ConnectedComponent.eq]
  exact rt.component_reachable_in_induceID J.2 hv' hv

lemma componentToCC_supp (D : Finset V) (J : ↥(rt.components D)) :
    (rt.componentToCC D J).supp = {x : ↥(rt.I \ D) | x.1 ∈ J.1} := by
  classical
  ext x
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  constructor
  · intro h
    let v0 : V := (rt.component_nonempty J.2).choose
    have hv0 : v0 ∈ J.1 := (rt.component_nonempty J.2).choose_spec
    have h' : (rt.induceID D).connectedComponentMk x =
        (rt.induceID D).connectedComponentMk
          ⟨v0, rt.component_subset_I_sdiff J.2 hv0⟩ := by
      dsimp [componentToCC] at h
      exact h
    rw [SimpleGraph.ConnectedComponent.eq] at h'
    exact rt.mem_component_of_reachable_in_induceID J.2 hv0 x.2 h'.symm
  · intro hx
    rw [rt.componentToCC_eq D J hx]

lemma componentToCC_injective (D : Finset V) :
    Function.Injective (rt.componentToCC D) := by
  classical
  intro J1 J2 h
  have hsupp : (rt.componentToCC D J1).supp = (rt.componentToCC D J2).supp := by
    rw [h]
  rw [rt.componentToCC_supp D J1, rt.componentToCC_supp D J2] at hsupp
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    have hxID : x ∈ rt.I \ D := rt.component_subset_I_sdiff J1.2 hx
    have hxset : (⟨x, hxID⟩ : ↥(rt.I \ D)) ∈
        {y : ↥(rt.I \ D) | y.1 ∈ J1.1} := hx
    rw [hsupp] at hxset
    exact hxset
  · intro hx
    have hxID : x ∈ rt.I \ D := rt.component_subset_I_sdiff J2.2 hx
    have hxset : (⟨x, hxID⟩ : ↥(rt.I \ D)) ∈
        {y : ↥(rt.I \ D) | y.1 ∈ J2.1} := hx
    rw [← hsupp] at hxset
    exact hxset

lemma componentToCC_surjective (D : Finset V) :
    Function.Surjective (rt.componentToCC D) := by
  classical
  intro c
  obtain ⟨x, hx⟩ := c.exists_rep
  obtain ⟨J, hJ, hxJ⟩ := rt.exists_component_mem x.2
  refine ⟨⟨J, hJ⟩, ?_⟩
  rw [rt.componentToCC_eq D ⟨J, hJ⟩ hxJ]
  have hsub : (⟨x.1, rt.component_subset_I_sdiff hJ hxJ⟩ : ↥(rt.I \ D)) = x := by
    apply Subtype.ext
    rfl
  rw [hsub]
  exact hx

noncomputable def componentEquiv (D : Finset V) :
    ↥(rt.components D) ≃ (rt.induceID D).ConnectedComponent :=
  Equiv.ofBijective (rt.componentToCC D)
    ⟨rt.componentToCC_injective D, rt.componentToCC_surjective D⟩

lemma components_card_eq_connectedComponent (D : Finset V) :
    (rt.components D).card = Nat.card (rt.induceID D).ConnectedComponent := by
  classical
  have h := Fintype.card_congr (rt.componentEquiv D)
  calc
    (rt.components D).card = Fintype.card ↥(rt.components D) :=
      (Fintype.card_coe (rt.components D)).symm
    _ = Fintype.card (rt.induceID D).ConnectedComponent := h
    _ = Nat.card (rt.induceID D).ConnectedComponent :=
      (Nat.card_eq_fintype_card).symm

lemma ecard_induceID_add_components_card (D : Finset V) :
    ecard (rt.induceID D) + (rt.components D).card = (rt.I \ D).card := by
  classical
  have hacyc : (rt.induceID D).IsAcyclic := rt.isTree.isAcyclic.induce _
  have h := SimpleGraph.IsAcyclic.ncard_edgeSet_add_card_connectedComponent
    (G := rt.induceID D) hacyc
  have hedge : (rt.induceID D).edgeSet.ncard = ecard (rt.induceID D) := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  have hcomp : Nat.card (rt.induceID D).ConnectedComponent =
      (rt.components D).card :=
    (rt.components_card_eq_connectedComponent D).symm
  have hcard : Nat.card ↥(rt.I \ D) = (rt.I \ D).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hedge, hcomp, hcard] at h
  exact h

lemma cross_card_add_one {D : Finset V} (hDI : D ⊆ rt.I) :
    ((rt.edgeFinsetIn rt.I) \
      (rt.edgeFinsetIn D ∪ rt.edgeFinsetIn (rt.I \ D))).card + 1 =
      (rt.components D).card + (rt.components (rt.I \ D)).card := by
  classical
  have hedge := rt.ecard_induce_I_eq_add hDI
  have hI0 := tree_ecard_add_one (rt.G.induce (rt.I : Set V)) rt.isTree_induce_I
  have hI' : ecard (rt.G.induce (rt.I : Set V)) + 1 = rt.I.card := by
    rw [← Fintype.card_coe (rt.I)]
    exact hI0
  have hcardI := Finset.card_sdiff_add_card_eq_card hDI
  have hforestID := rt.ecard_induceID_add_components_card D
  have hforestID' : ecard (rt.G.induce ((rt.I \ D : Finset V) : Set V)) +
      (rt.components D).card = (rt.I \ D).card := by
    simpa [induceID] using hforestID
  have hforestD := rt.ecard_induceID_add_components_card (rt.I \ D)
  unfold induceID at hforestD
  rw [rt.sdiff_sdiff_eq_of_subset hDI] at hforestD
  have hforestD' : ecard (rt.G.induce (D : Set V)) +
      (rt.components (rt.I \ D)).card = D.card := hforestD
  omega

end LeafRootedTree

end LeafCondition
