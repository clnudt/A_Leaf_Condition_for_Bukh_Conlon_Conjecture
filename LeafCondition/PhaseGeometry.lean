import LeafCondition.PhaseInterface
import LeafCondition.ComponentPartition
import LeafCondition.BranchGeometry
import LeafCondition.PhaseLaw
import Mathlib

/-!
# Geometry of a pending boundary vertex

For a component `U` of `T[I \\ D]` and a boundary vertex `y ∈ B_U`, we construct
the branch of `T[I]` through `y` at its neighbour `u ∈ U`, and verify the
geometric hypotheses of the interface law.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The image in `↥I` of a subset of `I`. -/
noncomputable def imageInI (S : Finset V) : Finset ↥rt.I :=
  Finset.univ.filter (fun z : ↥rt.I => z.1 ∈ S)

lemma mem_imageInI {S : Finset V} {z : ↥rt.I} :
    z ∈ rt.imageInI S ↔ z.1 ∈ S := by
  classical
  simp [imageInI]

noncomputable def induce_imageInI_iso (S : Finset V) (hS : S ⊆ rt.I) :
    ((innerGraph rt).induce (↑(rt.imageInI S) : Set ↥rt.I)) ≃g
      (rt.G.induce (↑S : Set V)) := by
  classical
  refine
    { toFun := fun z => ⟨z.1.1, (rt.mem_imageInI.mp z.2)⟩
      invFun := fun v => ⟨⟨v.1, hS v.2⟩, by
        simpa [mem_imageInI, Finset.mem_coe] using v.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro v
        apply Subtype.ext
        rfl
      map_rel_iff' := by
        intro z w
        rfl }

lemma connected_imageInI {S : Finset V} (hS : S ⊆ rt.I)
    (hconn : (rt.G.induce (↑S : Set V)).Connected) :
    ((innerGraph rt).induce (↑(rt.imageInI S) : Set ↥rt.I)).Connected := by
  classical
  have iso := rt.induce_imageInI_iso S hS
  exact iso.connected_iff.mpr hconn

/-- Inclusion of the induced graph on `S ⊆ I` into `T[I]`. -/
noncomputable def induce_to_innerGraph {S : Finset V} (hS : S ⊆ rt.I) :
    (rt.G.induce (↑S : Set V)) →g innerGraph rt :=
  { toFun := fun x => ⟨x.1, hS x.2⟩
    map_rel' := by intro x y hxy; exact hxy }

lemma support_map_induce_to_innerGraph_subset {S : Finset V} (hS : S ⊆ rt.I)
    {u v : ↥(S : Set V)} (p : (rt.G.induce (↑S : Set V)).Walk u v) :
    ∀ z ∈ (p.map (rt.induce_to_innerGraph hS)).support, z.1 ∈ S := by
  classical
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
  exact y.2

/-- A component of `T[I \ {u}]` has an edge to `u`. -/
lemma exists_adj_of_component_removed {u : V} (huI : u ∈ rt.I) {C : Finset V}
    (hC : C ∈ rt.components {u}) :
    ∃ c ∈ C, rt.G.Adj c u := by
  classical
  obtain ⟨x, hxC⟩ := rt.component_nonempty hC
  have hxI : x ∈ rt.I := (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hC hxC)).1
  let xI : ↥rt.I := ⟨x, hxI⟩
  let uI : ↥rt.I := ⟨u, huI⟩
  have huC : u ∉ C := by
    have hsub := rt.component_subset_I_sdiff hC
    intro huC
    exact (Finset.mem_sdiff.mp (hsub huC)).2 (by simp)
  have hx_img : xI ∈ (rt.imageInI C : Set ↥rt.I) := by
    rw [Finset.mem_coe, rt.mem_imageInI]
    exact hxC
  have hu_img : uI ∉ (rt.imageInI C : Set ↥rt.I) := by
    intro hu
    rw [Finset.mem_coe, rt.mem_imageInI] at hu
    exact huC hu
  obtain ⟨p⟩ := rt.isTree_induce_I.connected.preconnected xI uI
  obtain ⟨a, ha, b, hb, hadj, _, _⟩ :=
    Walk.exists_adj_of_mem_not_mem p hx_img hu_img
  have hbu : b = uI := by
    by_contra hne
    have hbne : b.1 ≠ u := by
      intro h
      exact hne (Subtype.ext h)
    have hbID : b.1 ∈ rt.I \ {u} := by
      rw [Finset.mem_sdiff]
      exact ⟨b.2, by simpa using hbne⟩
    have hbC : b.1 ∉ C := by
      intro hbC
      exact hb (by rw [Finset.mem_coe, rt.mem_imageInI]; exact hbC)
    have haC : a.1 ∈ C := by
      rw [Finset.mem_coe, rt.mem_imageInI] at ha
      exact ha
    have hadj' : rt.G.Adj b.1 a.1 := hadj.symm
    exact (rt.component_no_cross hC hbID hbC haC) hadj'
  refine ⟨a.1, ?_, ?_⟩
  · rw [Finset.mem_coe, rt.mem_imageInI] at ha
    exact ha
  · have h := hadj
    rw [hbu] at h
    exact h

/-- If `A` is the component of `T[I \ {u}]` through `y`, then no vertex of
an old component containing `u` lies in `A`. -/
lemma imageInI_component_disjoint
    {D Uset : Finset V} (hU : Uset ∈ rt.components D)
    {y : V} (hyB : y ∈ rt.Bset Uset)
    {u : V} (huU : u ∈ Uset) (huy : rt.G.Adj u y)
    {A_V : Finset V} (hAcomp : A_V ∈ rt.components {u}) (hyAV : y ∈ A_V) :
    ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ rt.imageInI A_V := by
  classical
  let uI : ↥rt.I := ⟨u, rt.component_subset_I hU huU⟩
  let yI : ↥rt.I := ⟨y, rt.Bset_subset_I Uset hyB⟩
  have hAVI : A_V ⊆ rt.I := rt.component_subset_I hAcomp
  have hAconn : ((innerGraph rt).induce (↑(rt.imageInI A_V) : Set ↥rt.I)).Connected :=
    rt.connected_imageInI hAVI (rt.component_connected hAcomp)
  have huA : uI ∉ rt.imageInI A_V := by
    intro h
    have huAV : u ∈ A_V := rt.mem_imageInI.mp h
    exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hAcomp huAV)).2 (by simp)
  have hyIA : yI ∈ rt.imageInI A_V := rt.mem_imageInI.mpr hyAV
  have huyH : (innerGraph rt).Adj uI yI := by
    simpa [innerGraph, uI, yI] using huy
  have hy_notU : y ∉ Uset := (rt.mem_Bset.mp hyB).2.1
  intro z hz hzA
  have hzAV : z ∈ A_V := rt.mem_imageInI.mp hzA
  obtain ⟨q⟩ := (rt.component_connected hU).preconnected ⟨u, huU⟩ ⟨z, hz⟩
  let p : (innerGraph rt).Walk uI
      ⟨z, rt.component_subset_I hU hz⟩ :=
    q.map (rt.induce_to_innerGraph (rt.component_subset_I hU))
  have hp_support : ∀ w ∈ p.support, w.1 ∈ Uset := by
    intro w hw
    exact rt.support_map_induce_to_innerGraph_subset (rt.component_subset_I hU) q w hw
  let pr : (innerGraph rt).Walk ⟨z, rt.component_subset_I hU hz⟩ uI := p.reverse
  have hzAco : (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∈
      ((rt.imageInI A_V : Finset ↥rt.I) : Set ↥rt.I) := by
    exact Finset.mem_coe.mpr hzA
  have huAco : uI ∉ ((rt.imageInI A_V : Finset ↥rt.I) : Set ↥rt.I) := by
    exact fun h => huA (Finset.mem_coe.mp h)
  obtain ⟨a, haA, b, hbA, hadj, hap, hbp⟩ :=
    Walk.exists_adj_of_mem_not_mem pr hzAco huAco
  have hpr_support : ∀ w ∈ pr.support, w.1 ∈ Uset := by
    intro w hw
    have hw' := hw
    rw [SimpleGraph.Walk.support_reverse] at hw'
    exact hp_support w (List.mem_reverse.mp hw')
  have haU : a.1 ∈ Uset := hpr_support a hap
  have hbU : b.1 ∈ Uset := hpr_support b hbp
  have haAF : a ∈ rt.imageInI A_V := Finset.mem_coe.mp haA
  have hbAF : b ∉ rt.imageInI A_V := fun h => hbA (Finset.mem_coe.mpr h)
  by_cases hbu : b = uI
  · have hua : (innerGraph rt).Adj uI a := by
      have := hadj
      rw [hbu] at this
      exact this.symm
    have hay : a = yI :=
      IsTree.atMostOneAdjacentOfConnected rt.isTree_induce_I hAconn huA
        a haAF yI hyIA hua huyH
    have hyU : y ∈ Uset := by
      have h1 : yI.1 ∈ Uset := by simpa [hay] using haU
      simpa [yI] using h1
    exact hy_notU hyU
  · have hbne : b.1 ≠ u := by
      intro h
      exact hbu (Subtype.ext h)
    have hbID : b.1 ∈ rt.I \ {u} := by
      rw [Finset.mem_sdiff]
      exact ⟨b.2, by simpa using hbne⟩
    have hbAV : b.1 ∉ A_V := by
      intro hbAV
      exact hbAF (rt.mem_imageInI.mpr hbAV)
    have haAV : a.1 ∈ A_V := rt.mem_imageInI.mp haAF
    have hadjV : rt.G.Adj b.1 a.1 := hadj.symm
    exact (rt.component_no_cross hAcomp hbID hbAV haAV) hadjV

/-- No boundary vertex of the old component other than `y` lies in the branch
through `y`. -/
lemma imageInI_Bset_disjoint
    {D Uset : Finset V} (hU : Uset ∈ rt.components D)
    {y : V} (hyB : y ∈ rt.Bset Uset)
    {u : V} (huU : u ∈ Uset) (huy : rt.G.Adj u y)
    {A_V : Finset V} (hAcomp : A_V ∈ rt.components {u}) (hyAV : y ∈ A_V) :
    ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ rt.imageInI A_V := by
  classical
  let uI : ↥rt.I := ⟨u, rt.component_subset_I hU huU⟩
  let yI : ↥rt.I := ⟨y, rt.Bset_subset_I Uset hyB⟩
  have hAVI : A_V ⊆ rt.I := rt.component_subset_I hAcomp
  have hAconn : ((innerGraph rt).induce (↑(rt.imageInI A_V) : Set ↥rt.I)).Connected :=
    rt.connected_imageInI hAVI (rt.component_connected hAcomp)
  have huA : uI ∉ rt.imageInI A_V := by
    intro h
    have huAV : u ∈ A_V := rt.mem_imageInI.mp h
    exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hAcomp huAV)).2 (by simp)
  have hyIA : yI ∈ rt.imageInI A_V := rt.mem_imageInI.mpr hyAV
  have huyH : (innerGraph rt).Adj uI yI := by
    simpa [innerGraph, uI, yI] using huy
  intro z hzB hzy hzA
  have hzAV : z ∈ A_V := rt.mem_imageInI.mp hzA
  obtain ⟨v, hvU, hvz⟩ := (rt.mem_Bset.mp hzB).2.2
  by_cases hvu : v = u
  · subst v
    have hzI_ne : (⟨z, rt.Bset_subset_I Uset hzB⟩ : ↥rt.I) ≠ yI := by
      intro h
      exact hzy (by simpa [yI] using congrArg Subtype.val h)
    have huz : (innerGraph rt).Adj uI ⟨z, rt.Bset_subset_I Uset hzB⟩ := by
      simpa [innerGraph, uI] using hvz
    have hzy : (⟨z, rt.Bset_subset_I Uset hzB⟩ : ↥rt.I) = yI :=
      IsTree.atMostOneAdjacentOfConnected rt.isTree_induce_I hAconn huA
        ⟨z, rt.Bset_subset_I Uset hzB⟩ hzA yI hyIA huz huyH
    exact hzI_ne hzy
  · have hvI : (⟨v, rt.component_subset_I hU hvU⟩ : ↥rt.I) ∉ rt.imageInI A_V :=
      rt.imageInI_component_disjoint hU hyB huU huy hAcomp hyAV v hvU
    have hvAV : v ∉ A_V := by
      intro hvAV
      exact hvI (rt.mem_imageInI.mpr hvAV)
    have hvID : v ∈ rt.I \ {u} := by
      rw [Finset.mem_sdiff]
      exact ⟨rt.component_subset_I hU hvU, by simpa using hvu⟩
    exact (rt.component_no_cross hAcomp hvID hvAV hzAV) hvz

/-- The complement of the branch component is connected. -/
lemma connected_compl_imageInI {u : V} (huI : u ∈ rt.I)
    {A_V : Finset V} (hAcomp : A_V ∈ rt.components {u}) :
    ((innerGraph rt).induce
      (↑(Finset.univ \ rt.imageInI A_V) : Set ↥rt.I)).Connected := by
  classical
  let A := rt.imageInI A_V
  let W2 := (Finset.univ \ A : Finset ↥rt.I)
  let H2 := (innerGraph rt).induce (↑W2 : Set ↥rt.I)
  change H2.Connected
  have huAV : u ∉ A_V := by
    intro huAV
    exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hAcomp huAV)).2 (by simp)
  have huA : (⟨u, huI⟩ : ↥rt.I) ∉ A := by
    intro h
    exact huAV (rt.mem_imageInI.mp h)
  let uH2 : ↥(W2 : Set ↥rt.I) := ⟨⟨u, huI⟩, by
    have : (⟨u, huI⟩ : ↥rt.I) ∈ W2 := by
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, huA⟩
    simpa using this⟩
  have reach : ∀ x : ↥(W2 : Set ↥rt.I), H2.Reachable x uH2 := by
    intro x
    have hx2 : x.1 ∈ W2 := by simpa using x.2
    have hx_notA : x.1 ∉ A := (Finset.mem_sdiff.mp hx2).2
    have hx_notAV : x.1.1 ∉ A_V := by
      intro h
      exact hx_notA (rt.mem_imageInI.mpr h)
    by_cases hxu : x.1.1 = u
    · have hx_eq : x = uH2 := by
        apply Subtype.ext
        apply Subtype.ext
        exact hxu
      exact ⟨(SimpleGraph.Walk.nil : H2.Walk uH2 uH2).copy hx_eq.symm rfl⟩
    · have hxid : x.1.1 ∈ rt.I \ {u} := by
        rw [Finset.mem_sdiff]
        exact ⟨x.1.2, by simpa using hxu⟩
      obtain ⟨C, hC, hxC⟩ := rt.exists_component_mem hxid
      have hCne : C ≠ A_V := by
        intro h
        apply hx_notAV
        rw [← h]
        exact hxC
      obtain ⟨c, hcC, hcu⟩ := rt.exists_adj_of_component_removed huI hC
      let xC : ↥(C : Set V) := ⟨x.1.1, hxC⟩
      let cC : ↥(C : Set V) := ⟨c, hcC⟩
      obtain ⟨q⟩ := (rt.component_connected hC).preconnected xC cC
      let toH2 : ↥(C : Set V) → ↥(W2 : Set ↥rt.I) := fun y =>
        ⟨⟨y.1, rt.component_subset_I hC y.2⟩, by
          have hyI : y.1 ∈ rt.I := rt.component_subset_I hC y.2
          have hyNotAV : y.1 ∉ A_V := by
            intro hyAV
            exact hCne (rt.component_eq_of_mem_inter hC hAcomp y.2 hyAV)
          have hyNotA : (⟨y.1, hyI⟩ : ↥rt.I) ∉ A := by
            intro h
            exact hyNotAV (rt.mem_imageInI.mp h)
          have hyW2 : (⟨y.1, hyI⟩ : ↥rt.I) ∈ W2 := by
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, hyNotA⟩
          simpa using hyW2⟩
      let φ : (rt.G.induce (↑C : Set V)) →g H2 :=
        { toFun := toH2
          map_rel' := by intro y z hyz; exact hyz }
      let p : H2.Walk (φ xC) (φ cC) := q.map φ
      have hx_eq : φ xC = x := by
        apply Subtype.ext
        apply Subtype.ext
        rfl
      have h_edge : H2.Adj (φ cC) uH2 := by
        change rt.G.Adj c u
        exact hcu
      exact ⟨(p.concat h_edge).copy hx_eq rfl⟩
  refine { preconnected := ?_, nonempty := ⟨uH2⟩ }
  intro x y
  obtain ⟨wx⟩ := reach x
  obtain ⟨wy⟩ := reach y
  exact ⟨wx.append wy.reverse⟩

/-- For every boundary vertex `y` of an old component `U`, there is a
neighbour `u ∈ U` and a branch `A` of `T[I]` at `u` satisfying all geometric
hypotheses of the interface law. -/
lemma exists_interface_data {D Uset : Finset V} (hU : Uset ∈ rt.components D)
    {y : V} (hyB : y ∈ rt.Bset Uset) :
    ∃ (u : V) (huU : u ∈ Uset) (A : Finset ↥rt.I),
      let uI : ↥rt.I := ⟨u, rt.component_subset_I hU huU⟩
      let yI : ↥rt.I := ⟨y, rt.Bset_subset_I Uset hyB⟩
      rt.G.Adj u y ∧
      uI ∉ A ∧ yI ∈ A ∧
      ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree ∧
      ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) ∧
      (∀ z (hz : z ∈ Uset),
        (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A) ∧
      (∀ z (hz : z ∈ rt.Bset Uset), z ≠ y →
        (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A) := by
  classical
  obtain ⟨u, huU, huy⟩ := (rt.mem_Bset.mp hyB).2.2
  let uI : ↥rt.I := ⟨u, rt.component_subset_I hU huU⟩
  let yI : ↥rt.I := ⟨y, rt.Bset_subset_I Uset hyB⟩
  have hy_ne_u : y ≠ u := by
    intro h
    exact (rt.mem_Bset.mp hyB).2.1 (by rw [h]; exact huU)
  have hyID : y ∈ rt.I \ {u} := by
    rw [Finset.mem_sdiff]
    exact ⟨rt.Bset_subset_I Uset hyB, by simpa using hy_ne_u⟩
  obtain ⟨A_V, hAcomp, hyAV⟩ := rt.exists_component_mem hyID
  let A : Finset ↥rt.I := rt.imageInI A_V
  have hAVI : A_V ⊆ rt.I := rt.component_subset_I hAcomp
  have hAconn : ((innerGraph rt).induce (↑A : Set ↥rt.I)).Connected :=
    rt.connected_imageInI hAVI (rt.component_connected hAcomp)
  have huA : uI ∉ A := by
    intro h
    have huAV : u ∈ A_V := rt.mem_imageInI.mp h
    exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hAcomp huAV)).2 (by simp)
  have hyA : yI ∈ A := by
    exact rt.mem_imageInI.mpr hyAV
  have huyH : (innerGraph rt).Adj uI yI := by
    simpa [innerGraph, uI, yI] using huy
  have hH1conn : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).Connected :=
    connected_induce_insert hAconn huA hyA huyH
  have hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree :=
    ⟨hH1conn, rt.isTree_induce_I.isAcyclic.induce _⟩
  have hH2conn : ((innerGraph rt).induce
      (↑(Finset.univ \ A) : Set ↥rt.I)).Connected := by
    simpa [A] using rt.connected_compl_imageInI (rt.component_subset_I hU huU) hAcomp
  have hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree :=
    ⟨hH2conn, rt.isTree_induce_I.isAcyclic.induce _⟩
  have hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b := by
    intro a ha b hb
    have hb_not_insert : b ∉ insert uI A := (Finset.mem_sdiff.mp hb).2
    have hbA : b ∉ A := by
      intro hbA
      exact hb_not_insert (by simp [hbA])
    have hb_ne_u : b ≠ uI := by
      intro h
      exact hb_not_insert (by simp [h])
    have hbne : b.1 ≠ u := by
      intro h
      exact hb_ne_u (Subtype.ext h)
    have haAV : a.1 ∈ A_V := rt.mem_imageInI.mp ha
    have hbAV : b.1 ∉ A_V := by
      intro hbAV
      exact hbA (rt.mem_imageInI.mpr hbAV)
    have hbID : b.1 ∈ rt.I \ {u} := by
      rw [Finset.mem_sdiff]
      exact ⟨b.2, by simpa using hbne⟩
    intro hadj
    exact (rt.component_no_cross hAcomp hbID hbAV haAV) hadj.symm
  have hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A := by
    simpa [A] using rt.imageInI_component_disjoint hU hyB huU huy hAcomp hyAV
  have hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A := by
    simpa [A] using rt.imageInI_Bset_disjoint hU hyB huU huy hAcomp hyAV
  refine ⟨u, huU, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact huy
  · exact huA
  · exact hyA
  · exact hH1
  · exact hH2
  · exact hnoCross
  · exact hUA
  · exact hBA

end LeafRootedTree

end LeafCondition
