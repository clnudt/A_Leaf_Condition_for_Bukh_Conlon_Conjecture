import LeafCondition.PhaseSupportEvent
import LeafCondition.ComponentPartition

/-! # Data for the phase step

The component `J0` of `I \ D'` containing `Uset` and the selected boundary
vertex `y`, and a finite-uniformity principle for eventual unselected bounds.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma dR_pos_of_admissible {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    ∀ v ∈ rt.I, 0 < rt.dR v := by
  intro v hv
  have h := hadm.2.1 v hv
  linarith

lemma exists_component_containing_Uset {D Dstar : Finset V}
    (hDstarD : Dstar ⊆ D)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (huy : rt.G.Adj uI.1 yI.1)
    (hyD : yI.1 ∉ Dstar) :
    ∃ J0 : ↥(rt.components Dstar), Uset ⊆ J0.1 ∧ yI.1 ∈ J0.1 := by
  classical
  have huID : uI.1 ∈ rt.I \ Dstar := by
    have huID' := rt.component_subset_I_sdiff hU huU
    have huI : uI.1 ∈ rt.I := (Finset.mem_sdiff.mp huID').1
    have huD : uI.1 ∉ D := (Finset.mem_sdiff.mp huID').2
    refine Finset.mem_sdiff.mpr ⟨huI, ?_⟩
    intro huDstar
    exact huD (hDstarD huDstar)
  obtain ⟨J0, hJ0mem, huJ0⟩ := rt.exists_component_mem huID
  have hinter : (Uset ∩ J0).Nonempty :=
    ⟨uI.1, Finset.mem_inter.mpr ⟨huU, huJ0⟩⟩
  have hUsub : Uset ⊆ J0 :=
    rt.component_refines_of_subset hDstarD hU hJ0mem hinter
  have hyJ0 : yI.1 ∈ J0 := by
    by_contra hyNot
    have hyID : yI.1 ∈ rt.I \ Dstar := Finset.mem_sdiff.mpr ⟨yI.2, hyD⟩
    exact (rt.component_no_cross hJ0mem hyID hyNot huJ0) huy.symm
  exact ⟨⟨J0, hJ0mem⟩, hUsub, hyJ0⟩

lemma eventually_forall_of_eventually {ι : Type*} (S : Finset ι)
    (P : ι → ℕ → Prop)
    (h : ∀ a ∈ S, ∀ᶠ j in Filter.atTop, P a j) :
    ∀ᶠ j in Filter.atTop, ∀ a ∈ S, P a j := by
  classical
  revert h
  refine Finset.induction_on S ?_ ?_
  · intro h
    exact Filter.Eventually.of_forall (by simp)
  · intro a S' ha ih h
    have ha' : ∀ᶠ j in Filter.atTop, P a j := h a (Finset.mem_insert_self a S')
    have hS' : ∀ᶠ j in Filter.atTop, ∀ b ∈ S', P b j :=
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    filter_upwards [ha', hS'] with j haj hSj
    intro b hb
    rw [Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · exact haj
    · exact hSj b hb

lemma selectedRoot_not_mem_Rset_of_parent_mem_pending
    {D D' : Finset V} {yI : ↥rt.I} {J : Finset V}
    (hJ : J ∈ rt.components D') (hyD' : yI.1 ∈ D') (r : ↥(rt.Rset D))
    (hr : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ = yI) :
    r.1 ∉ rt.Rset J := by
  intro hrJ
  have hparent : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ J :=
    rt.rootParent_mem_of_mem_Rset (D := J)
      (r := ⟨r.1, rt.Rset_subset_R D r.2⟩) hrJ
  rw [hr] at hparent
  have hJsub : J ⊆ rt.I \ D' := rt.component_subset_I_sdiff hJ
  exact (Finset.mem_sdiff.mp (hJsub hparent)).2 hyD'

lemma selectedRoot_not_mem_rootBlock_of_parent_mem_pending
    {D D' : Finset V} {yI : ↥rt.I} {J : Finset V}
    (hJ : J ∈ rt.components D') (hyD' : yI.1 ∈ D') (r : ↥(rt.Rset D))
    (hr : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ = yI) :
    (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∉ rt.rootBlock J := by
  intro h
  exact rt.selectedRoot_not_mem_Rset_of_parent_mem_pending
    (D := D) (D' := D') (yI := yI) (J := J) hJ hyD' r hr
    ((rt.mem_rootBlock).mp h)

lemma selectedRoot_not_mem_Rset_sdiff_of_parent_mem_pending
    {D D' : Finset V} {yI : ↥rt.I}
    (hyD' : yI.1 ∈ D') (r : ↥(rt.Rset D))
    (hr : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ = yI) :
    r.1 ∉ rt.Rset (rt.I \ D') := by
  intro hrS
  rw [rt.Rset_sdiff_eq_biUnion_components D'] at hrS
  obtain ⟨J, hJ, hrJ⟩ := Finset.mem_biUnion.mp hrS
  exact rt.selectedRoot_not_mem_Rset_of_parent_mem_pending
    (D := D) (D' := D') (yI := yI) (J := J) hJ hyD' r hr hrJ

lemma newRootKernelSelected_eq_marginal_of_parent_mem_pending
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {Dstar : Finset V} (hDstarD : Dstar ⊆ D) (hyDstar : yI.1 ∈ Dstar)
    {J : Finset V} (hJ : J ∈ rt.components Dstar) :
    rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn Dstar J =
      rt.newRootKernelMarginal B hpos hn D J K := by
  have hyJ : yI.1 ∉ J := by
    intro hy
    exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hJ hy)).2 hyDstar
  exact rt.newRootKernelSelected_eq_of_not_mem B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn Dstar J hyJ

end LeafRootedTree

end LeafCondition
