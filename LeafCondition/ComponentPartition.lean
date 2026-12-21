import LeafCondition.PhaseBasic

/-!
# Connected components of `T[I \ D]`

This file proves the component bookkeeping used in the phase argument:
components cover `I \ D`, are pairwise disjoint, and their root sets are the
root sets of the partition.  All arguments take place in the ambient tree,
using finite walks whose support is contained in `I \ D`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- Vertices of `I \ D` reachable from `v` by a walk inside `I \ D`. -/
noncomputable def reachComp (D : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    ∃ p : rt.G.Walk v w, ∀ x ∈ p.support, x ∈ rt.I \ D)

lemma mem_reachComp {D : Finset V} {v w : V} :
    w ∈ rt.reachComp D v ↔
      ∃ p : rt.G.Walk v w, ∀ x ∈ p.support, x ∈ rt.I \ D := by
  classical
  simp [reachComp]

lemma self_mem_reachComp {D : Finset V} {v : V} (hv : v ∈ rt.I \ D) :
    v ∈ rt.reachComp D v := by
  rw [mem_reachComp]
  refine ⟨SimpleGraph.Walk.nil, ?_⟩
  intro x hx
  have hxv : x = v := by simpa using hx
  subst hxv
  exact hv

/-- A component is closed under walks whose support stays in `I \ D`. -/
lemma mem_of_walk_support {D J : Finset V} (hJ : J ∈ rt.components D) {u w : V}
    (hu : u ∈ J) {p : rt.G.Walk u w}
    (hp : ∀ x ∈ p.support, x ∈ rt.I \ D) : w ∈ J := by
  induction p with
  | nil => exact hu
  | @cons u v w hadj q ih =>
    have hvS : v ∈ rt.I \ D :=
      hp v (by simp)
    have hvJ : v ∈ J := by
      by_contra hvJ
      exact rt.component_no_cross hJ hvS hvJ hu hadj.symm
    exact ih hvJ (fun x hx => hp x (by exact List.mem_cons_of_mem u hx))

/-- The reachable set of `v` in `T[I \ D]` is a component. -/
lemma isComponent_reachComp (D : Finset V) {v : V} (hv : v ∈ rt.I \ D) :
    rt.IsComponent D (rt.reachComp D v) := by
  classical
  set J := rt.reachComp D v with hJdef
  have hvJ : v ∈ J := rt.self_mem_reachComp hv
  have hsub : J ⊆ rt.I \ D := by
    intro w hw
    obtain ⟨p, hp⟩ := (rt.mem_reachComp).mp hw
    exact hp w p.end_mem_support
  have hconn : (rt.G.induce (J : Set V)).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨v, hvJ⟩⟩ }
    intro a b
    obtain ⟨pa, hpa⟩ := (rt.mem_reachComp).mp a.2
    obtain ⟨pb, hpb⟩ := (rt.mem_reachComp).mp b.2
    have hpaJ : ∀ x ∈ pa.support, x ∈ (J : Set V) := by
      intro x hx
      change x ∈ rt.reachComp D v
      rw [mem_reachComp]
      refine ⟨pa.takeUntil x hx, ?_⟩
      intro y hy
      exact hpa y (SimpleGraph.Walk.support_takeUntil_subset_support pa hx hy)
    have hpbJ : ∀ x ∈ pb.support, x ∈ (J : Set V) := by
      intro x hx
      change x ∈ rt.reachComp D v
      rw [mem_reachComp]
      refine ⟨pb.takeUntil x hx, ?_⟩
      intro y hy
      exact hpb y (SimpleGraph.Walk.support_takeUntil_subset_support pb hx hy)
    have qa : (rt.G.induce (J : Set V)).Walk ⟨v, hvJ⟩ a :=
      pa.induce (J : Set V) hpaJ
    have qb : (rt.G.induce (J : Set V)).Walk ⟨v, hvJ⟩ b :=
      pb.induce (J : Set V) hpbJ
    exact ⟨(qa.reverse).append qb⟩
  have hcross : ∀ w ∈ rt.I \ D, w ∉ J → ∀ u ∈ J, ¬ rt.G.Adj w u := by
    intro w hwS hwJ u huJ hadj
    obtain ⟨p, hp⟩ := (rt.mem_reachComp).mp huJ
    have huw : rt.G.Adj u w := hadj.symm
    have hwalk : ∀ x ∈ (p.concat huw).support, x ∈ rt.I \ D := by
      intro x hx
      rw [SimpleGraph.Walk.support_concat] at hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hp x hx'
      · simp only [List.mem_singleton] at hx'
        exact hx' ▸ hwS
    exact hwJ ((rt.mem_reachComp).mpr ⟨p.concat huw, hwalk⟩)
  exact ⟨hsub, ⟨v, hvJ⟩, hconn, hcross⟩

/-- Every vertex of `I \ D` lies in a component. -/
lemma exists_component_mem {D : Finset V} {v : V} (hv : v ∈ rt.I \ D) :
    ∃ J ∈ rt.components D, v ∈ J := by
  classical
  refine ⟨rt.reachComp D v, ?_, ?_⟩
  · exact (rt.mem_components_iff).mpr (rt.isComponent_reachComp D hv)
  · exact rt.self_mem_reachComp hv

/-- A connected component admits an ambient walk between any two of its vertices. -/
lemma exists_walk_of_component {D J : Finset V} (hJ : J ∈ rt.components D)
    {u w : V} (hu : u ∈ J) (hw : w ∈ J) :
    ∃ p : rt.G.Walk u w, ∀ x ∈ p.support, x ∈ J := by
  classical
  have hconn := rt.component_connected hJ
  obtain ⟨q⟩ := hconn.preconnected ⟨u, hu⟩ ⟨w, hw⟩
  let f : (rt.G.induce (J : Set V)) →g rt.G :=
    { toFun := fun x => x.1
      map_rel' := fun h => h }
  refine ⟨q.map f, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact y.2

/-- Distinct components are disjoint. -/
theorem component_eq_of_mem_inter {D J1 J2 : Finset V}
    (h1 : J1 ∈ rt.components D) (h2 : J2 ∈ rt.components D)
    {v : V} (hv1 : v ∈ J1) (hv2 : v ∈ J2) : J1 = J2 := by
  apply Finset.Subset.antisymm
  · intro u hu
    obtain ⟨p, hpJ⟩ := rt.exists_walk_of_component h1 hv1 hu
    exact rt.mem_of_walk_support h2 hv2 (fun x hx =>
      rt.component_subset_I_sdiff h1 (hpJ x hx))
  · intro u hu
    obtain ⟨p, hpJ⟩ := rt.exists_walk_of_component h2 hv2 hu
    exact rt.mem_of_walk_support h1 hv1 (fun x hx =>
      rt.component_subset_I_sdiff h2 (hpJ x hx))

/-- The components form a partition of `I \ D`. -/
theorem biUnion_components (D : Finset V) :
    (rt.components D).biUnion id = rt.I \ D := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨J, hJ, hvJ⟩ := hv
    exact rt.component_subset_I_sdiff hJ hvJ
  · intro v hv
    obtain ⟨J, hJ, hvJ⟩ := rt.exists_component_mem hv
    rw [Finset.mem_biUnion]
    exact ⟨J, hJ, hvJ⟩

/-- Root sets of disjoint vertex sets are disjoint (roots have a unique neighbour). -/
lemma Rset_disjoint_of_disjoint {S T : Finset V} (hST : Disjoint S T) :
    Disjoint (rt.Rset S) (rt.Rset T) := by
  classical
  rw [Finset.disjoint_left]
  intro r hrS hrT
  obtain ⟨hrR, v, hvS, hvr⟩ := (rt.mem_Rset).mp hrS
  obtain ⟨_, w, hwT, hwr⟩ := (rt.mem_Rset).mp hrT
  obtain ⟨n, _hnadj, hnuniq⟩ := rt.exists_unique_root_nbr hrR
  have hvn : v = n := hnuniq v hvr.symm
  have hwn : w = n := hnuniq w hwr.symm
  have hvw : v = w := hvn.trans hwn.symm
  exact (Finset.disjoint_left.mp hST) hvS (hvw.symm ▸ hwT)

/-- The root sets of `D` and `I \ D` are disjoint. -/
lemma Rset_disjoint_sdiff (D : Finset V) :
    Disjoint (rt.Rset D) (rt.Rset (rt.I \ D)) := by
  classical
  apply rt.Rset_disjoint_of_disjoint
  exact Finset.disjoint_sdiff

/-- The root sets of `D` and `I \ D` cover the root set. -/
lemma Rset_union_sdiff (D : Finset V) :
    rt.Rset D ∪ rt.Rset (rt.I \ D) = rt.R := by
  classical
  have hD : D ∪ (rt.I \ D) = rt.I ∪ D := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  calc
    rt.Rset D ∪ rt.Rset (rt.I \ D)
        = rt.Rset (D ∪ (rt.I \ D)) := (rt.Rset_union D (rt.I \ D)).symm
    _ = rt.Rset (rt.I ∪ D) := by rw [hD]
    _ = rt.Rset rt.I ∪ rt.Rset D := rt.Rset_union rt.I D
    _ = rt.R ∪ rt.Rset D := by rw [rt.Rset_I_eq]
    _ = rt.R := Finset.union_eq_left.mpr (rt.Rset_subset_R D)

/-- The root set of `I \ D` is the union of the root sets of the components. -/
theorem Rset_sdiff_eq_biUnion_components (D : Finset V) :
    rt.Rset (rt.I \ D) = (rt.components D).biUnion (fun J => rt.Rset J) := by
  classical
  apply Finset.Subset.antisymm
  · intro r hr
    obtain ⟨hrR, v, hvS, hvr⟩ := (rt.mem_Rset).mp hr
    obtain ⟨J, hJ, hvJ⟩ := rt.exists_component_mem hvS
    rw [Finset.mem_biUnion]
    refine ⟨J, hJ, ?_⟩
    rw [rt.mem_Rset]
    exact ⟨hrR, v, hvJ, hvr⟩
  · intro r hr
    rw [Finset.mem_biUnion] at hr
    obtain ⟨J, hJ, hrJ⟩ := hr
    exact rt.Rset_mono (rt.component_subset_I_sdiff hJ) hrJ

/-- Root sets of distinct components are disjoint. -/
lemma Rset_disjoint_of_components {D J1 J2 : Finset V}
    (h1 : J1 ∈ rt.components D) (h2 : J2 ∈ rt.components D)
    (hne : J1 ≠ J2) : Disjoint (rt.Rset J1) (rt.Rset J2) := by
  classical
  apply rt.Rset_disjoint_of_disjoint
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hne (rt.component_eq_of_mem_inter h1 h2 hv1 hv2)

end LeafRootedTree

end LeafCondition
