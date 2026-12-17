import LeafCondition.PhaseStepData

/-! # The no-selected-pair retained-root marginal

When `y ∈ D'`, the selected roots are outside the retained root set, so
dispatching the resampling at the selected roots does not change the component
restrictions of the root record.  Thus the retained component family is
deterministic (equal to the old root record's component family).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 2000000 in
/-- In the `y ∈ D'` case the full-block kernel's retained component family is
the old root record's component family (as a point mass). -/
lemma fullBlockKernel_map_componentRset_eq_pure_of_parent_mem_pending
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U)
    (z : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :
    (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x z).map
      (fun s : rt.ExtSample U Uset yI =>
        rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2))
    = FinProb.pure
        (rt.componentRsetEquivRset D'
          (rt.restrictRset (rt.I \ D')
            ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)).symm z))) := by
  classical
  let w := (LeafCondition.blockEquiv (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)).symm z
  let c := rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') w)
  have hconst : ∀ rdata : rt.ResampleData U Uset yI,
      rt.componentRsetEquivRset D'
          (rt.restrictRset (rt.I \ D')
            (rt.assemble hU r1 r2 x
              (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata).1.2) = c := by
    intro rdata
    funext J
    funext r
    have hJ : J.1 ∈ rt.components D' := J.2
    have h1 : r1.1 ∉ rt.Rset J.1 :=
      rt.selectedRoot_not_mem_Rset_of_parent_mem_pending
        (D := D) (D' := D') (yI := yI) (J := J.1) hJ hyD' r1 hr1
    have h2 : r2.1 ∉ rt.Rset J.1 :=
      rt.selectedRoot_not_mem_Rset_of_parent_mem_pending
        (D := D) (D' := D') (yI := yI) (J := J.1) hJ hyD' r2 hr2
    have hass := rt.restrictRset_assemble_eq_modifyRsetJ
      (D := D) (Uset := Uset) (yI := yI) hU r1 r2 h12 x z rdata J.1
    rw [rt.modifyRsetJ_eq_self_of_not_mem r1 r2 J.1 rdata
      (rt.restrictRset J.1 w) h1 h2] at hass
    change rt.restrictRset (rt.I \ D')
        (rt.assemble hU r1 r2 x
          (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata).1.2
        ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff J.2) r.2⟩ =
      rt.restrictRset (rt.I \ D') w
        ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff J.2) r.2⟩
    rw [rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2),
      rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2)]
    rw [hass]
  simp only [fullBlockKernel, FinProb.map_map]
  have hfun : ((fun s : rt.ExtSample U Uset yI =>
      rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2)) ∘
      (fun rdata : rt.ResampleData U Uset yI =>
        rt.assemble hU r1 r2 x
          (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata)) =
      fun _ => c := by
    funext rdata
    exact hconst rdata
  rw [hfun]
  apply FinProb.ext_mass
  funext b
  rw [FinProb.map_const_mass, FinProb.pure_apply]
  change (if c = b then (1 : ℝ) else 0) = (if b = c then (1 : ℝ) else 0)
  by_cases h : c = b
  · subst h
    simp
  · have h' : b ≠ c := fun hbc => h hbc.symm
    simp [h, h']

set_option maxHeartbeats 2000000 in
/-- In the `y ∈ D'` case the extended kernel law and the old root law have the
same retained component-family marginal. -/
lemma extendedKernelLaw_map_componentRset_eq_rootLaw_of_parent_mem_pending
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
      (fun s : rt.ExtSample U Uset yI =>
        rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2))
    = (rt.rootLaw B hpos D K x).map
      (fun w : ↥rt.R → U =>
        rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') w)) := by
  classical
  rw [← rt.fullBlockLaw_bind_eq_extendedKernelLaw B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn x]
  rw [FinProb.map_bind]
  have hker : (fun z : (b : rt.BlockIndex D) →
        ↥(rt.rootBlockIndex D b) → U =>
      (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x z).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2))) =
      (fun z : (b : rt.BlockIndex D) →
        ↥(rt.rootBlockIndex D b) → U =>
        FinProb.pure
          (rt.componentRsetEquivRset D'
            (rt.restrictRset (rt.I \ D')
              ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D)).symm z)))) := by
    funext z
    exact rt.fullBlockKernel_map_componentRset_eq_pure_of_parent_mem_pending
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hyD'
      hr1 hr2 x z
  rw [hker]
  rw [FinProb.bind_pure]
  change (FinProb.pi (fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)).map
      (fun z =>
        rt.componentRsetEquivRset D'
          (rt.restrictRset (rt.I \ D')
            ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)).symm z))) =
    ((FinProb.pi (fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)).map
      (LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm).map
      (fun w => rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') w))
  rw [FinProb.map_map]
  rfl

set_option maxHeartbeats 2000000 in
/-- In the `y ∈ D'` case the extended kernel law and the no-selected-pair new
root law have the same `Rset(I \ D')`-marginal. -/
lemma extendedKernelLaw_map_restrictRset_eq_newRootKernelMarginal_of_parent_mem_pending
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
      (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
    = (rt.rootLaw B hpos D'
        (fun J => rt.newRootKernelMarginal B hpos hn D J K) x).map
      (fun w : ↥rt.R → U => rt.restrictRset (rt.I \ D') w) := by
  classical
  let e := rt.componentRsetEquivRset (U := U) D'
  let restExt : rt.ExtSample U Uset yI → (↥(rt.Rset (rt.I \ D')) → U) :=
    fun s => rt.restrictRset (rt.I \ D') s.1.2
  let restRoot : (↥rt.R → U) → (↥(rt.Rset (rt.I \ D')) → U) :=
    fun w => rt.restrictRset (rt.I \ D') w
  have hcomp := rt.extendedKernelLaw_map_componentRset_eq_rootLaw_of_parent_mem_pending
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hyD' hr1 hr2 x
  have hL : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map restExt
      = (rt.rootLaw B hpos D K x).map restRoot := by
    have hcancel : ∀ p : FinProb (↥(rt.Rset (rt.I \ D')) → U),
        (p.map e).map e.symm = p := by
      intro p
      rw [FinProb.map_map]
      have hfun : (⇑e.symm ∘ ⇑e) = id := by
        funext y
        exact e.symm_apply_apply y
      rw [hfun]
      exact FinProb.map_id p
    have hcomp' : ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn x).map restExt).map e
        = ((rt.rootLaw B hpos D K x).map restRoot).map e := by
      simpa only [restExt, restRoot, e, FinProb.map_map, Function.comp_def] using hcomp
    have hEl := congrArg (fun p => p.map e.symm) hcomp'
    rw [hcancel, hcancel] at hEl
    exact hEl
  rw [hL]
  exact rt.rootLaw_map_restrictRset_eq_updated B hpos hn hD' hDR K x

set_option maxHeartbeats 3000000 in
/-- The fixed-`x` local-coordinate marginal identity for the no-selected-pair
new phase law. -/
lemma localCoord_extendedKernelLaw_eq_newRootKernelMarginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) (J : Finset V) (hJ : J ∈ rt.components D') :
    ((rt.rootLaw B hpos D'
        (fun J => rt.newRootKernelMarginal B hpos hn D J K) x).map
        (fun w => (x, w))).map (rt.localCoordSample hJ)
      =
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map (rt.localCoordExt Uset yI hJ) := by
  classical
  let Kno : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelMarginal B hpos hn D J K
  let gx : (↥(rt.Rset (rt.I \ D')) → U) →
      (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun u =>
      ( rt.restrictX x J (rt.component_subset_I hJ),
        fun r : ↥(rt.Rset J) =>
          u ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff hJ) r.2⟩,
        rt.restrictB x J )
  have hgx : ∀ w : ↥rt.R → U,
      rt.localCoordSample hJ (x, w) = gx (rt.restrictRset (rt.I \ D') w) := by
    intro w
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext r
        change w ⟨r.1, rt.Rset_subset_R J r.2⟩ =
          w ⟨r.1, rt.Rset_subset_R (rt.I \ D')
            (rt.Rset_mono (rt.component_subset_I_sdiff hJ) r.2)⟩
        congr 1
      · rfl
  have hL : ((rt.rootLaw B hpos D' Kno x).map (fun w => (x, w))).map
        (rt.localCoordSample hJ)
      = ((rt.rootLaw B hpos D' Kno x).map
          (rt.restrictRset (rt.I \ D'))).map gx := by
    rw [FinProb.map_map]
    have hfun : (rt.localCoordSample hJ ∘ (fun w : ↥rt.R → U => (x, w))) =
        gx ∘ (fun w => rt.restrictRset (rt.I \ D') w) := by
      funext w
      exact hgx w
    rw [hfun, ← FinProb.map_map]
  have hRestr : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
      = (rt.otherBlockLaw B hpos D K x r1 r2).bind
        (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
          (fun rdata => rt.restrictRset (rt.I \ D')
            (rt.assemble hU r1 r2 x g rdata).1.2)) := by
    rw [rt.extendedKernelLaw_map_eq_bind B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x
      (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)]
  have hLocal : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map (rt.localCoordExt Uset yI hJ)
      = (rt.otherBlockLaw B hpos D K x r1 r2).bind
        (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
          (fun rdata => rt.localCoordExt Uset yI hJ
            (rt.assemble hU r1 r2 x g rdata))) := by
    rw [rt.extendedKernelLaw_map_eq_bind B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x (rt.localCoordExt Uset yI hJ)]
  have hinner : ∀ g,
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map
        (fun rdata => rt.localCoordExt Uset yI hJ (rt.assemble hU r1 r2 x g rdata))
      = (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map
        (fun rdata => gx (rt.restrictRset (rt.I \ D')
          (rt.assemble hU r1 r2 x g rdata).1.2)) := by
    intro g
    apply FinProb.map_congr
    intro rdata
    have h : rt.localCoordExt Uset yI hJ (rt.assemble hU r1 r2 x g rdata) =
        rt.localCoordSample hJ (x, (rt.assemble hU r1 r2 x g rdata).1.2) := rfl
    rw [h, hgx]
  have hR : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map (rt.localCoordExt Uset yI hJ)
      = ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x).map
          (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)).map gx := by
    rw [hLocal, hRestr, FinProb.map_bind]
    refine FinProb.bind_congr _ _ _ fun g => ?_
    rw [hinner g, FinProb.map_map]
    rfl
  rw [hL, hR]
  exact (congrArg (fun p => p.map gx)
    (rt.extendedKernelLaw_map_restrictRset_eq_newRootKernelMarginal_of_parent_mem_pending
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
      hyD' hr1 hr2 x)).symm

set_option maxHeartbeats 3000000 in
/-- The no-selected-pair inner phase law and the extended law have the same
local-coordinate `(X_J, W_J, X_{B_J})` marginal. -/
lemma innerPhaseLaw_localCoord_extendedLaw_newRootKernelMarginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D') :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).map
        (rt.localCoordSample hJ)
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map (rt.localCoordExt Uset yI hJ) := by
  classical
  unfold innerPhaseLaw phaseLaw
  rw [FinProb.map_bind]
  rw [rt.extendedLaw_eq_bind_extendedKernelLaw]
  rw [FinProb.map_bind]
  refine FinProb.bind_congr _ _ _ fun x => ?_
  exact rt.localCoord_extendedKernelLaw_eq_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 x J hJ

lemma innerPhaseLaw_condCoord_eq_extendedLaw_newRootKernelMarginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D') :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).map
        (fun ω => (rt.localW J ω, rt.localB J ω))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI => (rt.localW J s.1, rt.localB J s.1)) := by
  classical
  let π : (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) →
      (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun c => (c.2.1, c.2.2)
  have h := rt.innerPhaseLaw_localCoord_extendedLaw_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 J hJ
  have h' := congrArg (fun p => p.map π) h
  have hC : (fun ω : rt.Sample U => (rt.localW J ω, rt.localB J ω)) =
      π ∘ rt.localCoordSample hJ := by
    funext ω
    rfl
  have hC' : (fun s : rt.ExtSample U Uset yI =>
      (rt.localW J s.1, rt.localB J s.1)) =
      π ∘ rt.localCoordExt Uset yI hJ := by
    funext s
    rfl
  rw [hC, hC', ← FinProb.map_map, ← FinProb.map_map]
  exact h'

lemma innerPhaseLaw_expect_condCoord_eq_extendedLaw_newRootKernelMarginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D')
    (F : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).expect
        (fun ω => F (rt.localW J ω, rt.localB J ω))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI => F (rt.localW J s.1, rt.localB J s.1)) := by
  classical
  have h := congrArg (fun q => q.expect F)
    (rt.innerPhaseLaw_condCoord_eq_extendedLaw_newRootKernelMarginal
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
      hyD' hr1 hr2 J hJ)
  rw [FinProb.expect_map, FinProb.expect_map] at h
  exact h

lemma innerPhaseLaw_prob_condCoord_eq_extendedLaw_newRootKernelMarginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D')
    (S : Finset ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U))) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          (rt.localW J ω, rt.localB J ω) ∈ S))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (rt.localW J s.1, rt.localB J s.1) ∈ S)) := by
  classical
  have heq := rt.innerPhaseLaw_expect_condCoord_eq_extendedLaw_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 J hJ (fun z => if z ∈ S then 1 else 0)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let Wext : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  have h1 := FinProb.expect_indicator_comp
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)) W S
  have h2 := FinProb.expect_indicator_comp
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn)
    Wext S
  rw [h1, h2] at heq
  exact heq

set_option maxHeartbeats 3000000 in
/-- The no-selected-pair new phase law and the extended law have the same
retained phase-coordinate `(X_{D'}, W_{I \ D'})` marginal. -/
lemma innerPhaseLaw_map_phaseCoords_eq_extendedLaw_newRootKernelMarginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).map
        (rt.phaseCoords D' (hD'.trans hDI))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.phaseCoords D' (hD'.trans hDI) s.1) := by
  classical
  unfold innerPhaseLaw phaseLaw
  rw [FinProb.map_bind]
  rw [rt.extendedLaw_eq_bind_extendedKernelLaw]
  rw [FinProb.map_bind]
  refine FinProb.bind_congr _ _ _ fun x => ?_
  let Kno : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelMarginal B hpos hn D J K
  let Gx : (↥(rt.Rset (rt.I \ D')) → U) →
      (↥D' ⊕ ↥(rt.Rset (rt.I \ D')) → U) :=
    fun u => Sum.elim (fun d : ↥D' => x ⟨d.1, (hD'.trans hDI) d.2⟩) u
  have hL : ((rt.rootLaw B hpos D' Kno x).map (fun w => (x, w))).map
        (rt.phaseCoords D' (hD'.trans hDI))
      = ((rt.rootLaw B hpos D' Kno x).map
          (rt.restrictRset (rt.I \ D'))).map Gx := by
    rw [FinProb.map_map]
    have hfun : (rt.phaseCoords D' (hD'.trans hDI) ∘
        (fun w : ↥rt.R → U => (x, w))) =
        Gx ∘ (fun w => rt.restrictRset (rt.I \ D') w) := by
      funext w
      funext z
      rcases z with d | r
      · rfl
      · rfl
    rw [hfun, ← FinProb.map_map]
  have hRestr : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
      = (rt.otherBlockLaw B hpos D K x r1 r2).bind
        (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
          (fun rdata => rt.restrictRset (rt.I \ D')
            (rt.assemble hU r1 r2 x g rdata).1.2)) := by
    rw [rt.extendedKernelLaw_map_eq_bind B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x
      (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)]
  have hLocal : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' (hD'.trans hDI) s.1)
      = (rt.otherBlockLaw B hpos D K x r1 r2).bind
        (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
          (fun rdata => rt.phaseCoords D' (hD'.trans hDI)
            (rt.assemble hU r1 r2 x g rdata).1)) := by
    rw [rt.extendedKernelLaw_map_eq_bind B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x
      (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' (hD'.trans hDI) s.1)]
  have hinner : ∀ g,
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map
        (fun rdata => rt.phaseCoords D' (hD'.trans hDI)
          (rt.assemble hU r1 r2 x g rdata).1)
      = (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map
        (fun rdata => Gx (rt.restrictRset (rt.I \ D')
          (rt.assemble hU r1 r2 x g rdata).1.2)) := by
    intro g
    apply FinProb.map_congr
    intro rdata
    funext z
    rcases z with d | r
    · rfl
    · rfl
  have hR : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' (hD'.trans hDI) s.1)
      = ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x).map
          (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)).map Gx := by
    rw [hLocal, hRestr, FinProb.map_bind]
    refine FinProb.bind_congr _ _ _ fun g => ?_
    rw [hinner g, FinProb.map_map]
    rfl
  rw [hL, hR]
  exact (congrArg (fun q => q.map Gx)
    (rt.extendedKernelLaw_map_restrictRset_eq_newRootKernelMarginal_of_parent_mem_pending
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
      hyD' hr1 hr2 x)).symm

end LeafRootedTree

end LeafCondition
