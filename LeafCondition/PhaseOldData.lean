import LeafCondition.PhaseExtendedAcceptance
import LeafCondition.ResamplingCollision
import Mathlib

/-!
# Events depending only on the old data

The resampling step changes only the two selected root blocks.  This file
collects the notion of an event on `Sample U` that depends only on the inner
map and the root blocks other than the two selected ones, together with the
marginal identity expressing its probability under the root law as a sum over
the other block family.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- Two root records agree on all blocks except the two selected root blocks. -/
noncomputable def SameOtherBlocks {D : Finset V} (r1 r2 : ↥(rt.Rset D))
    (w w' : ↥rt.R → U) : Prop :=
  ∀ b : rt.OtherBlockIndex D r1 r2,
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w) b.1 =
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w') b.1

lemma assemble_sameOtherBlocks {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata1 rdata2 : rt.ResampleData U Uset yI) :
    rt.SameOtherBlocks r1 r2 (rt.assemble hU r1 r2 x g rdata1).1.2
      (rt.assemble hU r1 r2 x g rdata2).1.2 := by
  intro b
  have hb1 : b.1 ≠ Sum.inr r1 := b.2.1
  have hb2 : b.1 ≠ Sum.inr r2 := b.2.2
  rw [rt.assemble_blockEquiv hU r1 r2 x g rdata1 b.1 hb1 hb2,
    rt.assemble_blockEquiv hU r1 r2 x g rdata2 b.1 hb1 hb2]

noncomputable def otherBlockRestriction {D : Finset V} (r1 r2 : ↥(rt.Rset D))
    (w : ↥rt.R → U) :
    (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U :=
  fun b => (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) w) b.1

lemma sameOtherBlocks_assemble_of_restriction {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I} (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U) (w : ↥rt.R → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.SameOtherBlocks r1 r2 w
      (rt.assemble hU r1 r2 x (rt.otherBlockRestriction r1 r2 w) rdata).1.2 := by
  intro b
  rw [rt.assemble_blockEquiv hU r1 r2 x (rt.otherBlockRestriction r1 r2 w)
    rdata b.1 b.2.1 b.2.2]
  rfl

lemma phaseCoords_eq_of_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') :
    rt.phaseCoords D hDI (x, w) = rt.phaseCoords D hDI (x, w') := by
  funext i
  cases i with
  | inl d => rfl
  | inr r =>
      let wr : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩
      obtain ⟨b, hb_mem, _⟩ := rt.exists_unique_rootBlock D wr
      have hb_ne1 : b ≠ Sum.inr r1 := by
        intro hb
        have hmem : wr ∈ rt.rootBlockIndex D (Sum.inr r1) := by
          rw [← hb]
          exact hb_mem
        have hwr_eq : wr = ⟨r1.1, rt.Rset_subset_R D r1.2⟩ :=
          (rt.mem_rootBlockIndex_inr D r1 wr).mp hmem
        have hr1 : r.1 = r1.1 := by
          have := congrArg Subtype.val hwr_eq
          simpa using this
        have hr1_mem : r.1 ∈ rt.Rset D := by
          rw [hr1]
          exact r1.2
        exact (Finset.disjoint_left.mp (rt.Rset_disjoint_sdiff D)) hr1_mem r.2
      have hb_ne2 : b ≠ Sum.inr r2 := by
        intro hb
        have hmem : wr ∈ rt.rootBlockIndex D (Sum.inr r2) := by
          rw [← hb]
          exact hb_mem
        have hwr_eq : wr = ⟨r2.1, rt.Rset_subset_R D r2.2⟩ :=
          (rt.mem_rootBlockIndex_inr D r2 wr).mp hmem
        have hr2 : r.1 = r2.1 := by
          have := congrArg Subtype.val hwr_eq
          simpa using this
        have hr2_mem : r.1 ∈ rt.Rset D := by
          rw [hr2]
          exact r2.2
        exact (Finset.disjoint_left.mp (rt.Rset_disjoint_sdiff D)) hr2_mem r.2
      have hb_eq := h ⟨b, hb_ne1, hb_ne2⟩
      have hval := congrFun hb_eq ⟨wr, hb_mem⟩
      exact hval

lemma rootDBlocks_eq_of_sameOtherBlocks_of_ne {D : Finset V}
    (r1 r2 : ↥(rt.Rset D)) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') {r : ↥(rt.Rset D)}
    (hr1 : r ≠ r1) (hr2 : r ≠ r2) :
    rt.rootDBlocks D w r = rt.rootDBlocks D w' r := by
  funext z
  change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) w) (Sum.inr r) z =
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w') (Sum.inr r) z
  have hb := h ⟨Sum.inr r, by simpa using hr1, by simpa using hr2⟩
  exact congrFun hb z

noncomputable def oldEventLift (E : Finset (rt.Sample U)) (Uset : Finset V)
    (yI : ↥rt.I) : Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s => s.1 ∈ E)

lemma rootLaw_oldDataEvent_sum {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (rdata0 : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (E : Finset (rt.Sample U))
    (hE : ∀ (x : ↥rt.I → U) (w w' : ↥rt.R → U),
      rt.SameOtherBlocks r1 r2 w w' → ((x, w) ∈ E ↔ (x, w') ∈ E)) :
    (∑ w : ↥rt.R → U,
        (rt.rootLaw B hpos D K x).mass w *
          ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
           (if (x, w) ∈ E then 1 else 0))) =
      ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
          ((if rt.phaseCoords D hDI
              (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) *
           (if (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then 1 else 0)) := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  let P := FinProb.pi (rt.blockDist B hpos D K x)
  let i : rt.BlockIndex D := Sum.inr r1
  let j : rt.BlockIndex D := Sum.inr r2
  have hij : i ≠ j := by
    intro h
    exact h12 (by simpa [i, j] using h)
  let F : ((b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j}) →
      ↥(rt.rootBlockIndex D b.1) → U) → ℝ :=
    fun g =>
      (if rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) *
      (if (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then 1 else 0)
  have hroot : ∀ w : ↥rt.R → U,
      (rt.rootLaw B hpos D K x).mass w = P.mass (e w) := by
    intro w
    have hmap := congrArg (fun q : FinProb (∀ b : rt.BlockIndex D,
        ↥(rt.rootBlockIndex D b) → U) => q.mass (e w))
      (rt.rootLaw_map_blockEquiv B hpos D K x)
    rw [← hmap]
    rw [FinProb.map_equiv_mass]
    rw [e.symm_apply_apply]
  have hreindex :
      (∑ w : ↥rt.R → U,
        (rt.rootLaw B hpos D K x).mass w *
          ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
           (if (x, w) ∈ E then 1 else 0))) =
      ∑ f : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U,
        P.mass f * F (fun b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} => f b.1) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro w
    rw [hroot w]
    have hpc := rt.phaseCoords_blockEquiv_eq_assemble (hDI := hDI) hU r1 r2 x w rdata0
    have hmem := hE x w
      (rt.assemble hU r1 r2 x (rt.otherBlockRestriction r1 r2 w) rdata0).1.2
      (rt.sameOtherBlocks_assemble_of_restriction (D := D) hU r1 r2 x w rdata0)
    simp only [F]
    rw [hpc]
    change P.mass (e w) * ((if rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x (rt.otherBlockRestriction r1 r2 w) rdata0).1 = l
        then 1 else 0) * (if (x, w) ∈ E then 1 else 0)) =
      P.mass (e w) * ((if rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x (rt.otherBlockRestriction r1 r2 w) rdata0).1 = l
        then 1 else 0) * (if (x, (rt.assemble hU r1 r2 x
          (fun b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} => (e w) b.1)
          rdata0).1.2) ∈ E then 1 else 0))
    by_cases hw : (x, w) ∈ E
    · have hw' : (x, (rt.assemble hU r1 r2 x
          (fun b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} => (e w) b.1)
          rdata0).1.2) ∈ E := by
        exact hmem.mp hw
      simp [hw, hw']
    · have hw' : (x, (rt.assemble hU r1 r2 x
          (fun b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} => (e w) b.1)
          rdata0).1.2) ∉ E := by
        intro h
        exact hw (hmem.mpr h)
      simp [hw, hw']
  have hpi := FinProb.pi_sum_complement (p := rt.blockDist B hpos D K x)
    (i := i) (j := j) hij F
  have hlast :
      (∑ g : (b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j}) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (FinProb.pi (fun k : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} =>
          rt.blockDist B hpos D K x k.1)).mass g * F g) =
      ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g * F g := rfl
  exact hreindex.trans (hpi.trans hlast)

lemma acceptedMass_phaseFiber_inter_event_eq_xw {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (E : Finset (rt.Sample U)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ E) =
      ∑ x : ↥rt.I → U, ∑ w : ↥rt.R → U,
        if rt.phaseCoords D hDI (x, w) = l ∧ (x, w) ∈ E then
          (rt.innerLaw B hpos hE).mass x *
            (rt.rootLaw B hpos D K x).mass w *
            rt.acceptanceProductOfInner B hpos D hDI K h l x
        else 0 := by
  classical
  change (∑ ω ∈ rt.phaseFiber D hDI l ∩ E,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω) = _
  have hset : rt.phaseFiber D hDI l ∩ E =
      Finset.univ.filter (fun ω : rt.Sample U =>
        rt.phaseCoords D hDI ω = l ∧ ω ∈ E) := by
    rw [show rt.phaseFiber D hDI l =
        Finset.univ.filter (fun ω : rt.Sample U =>
          rt.phaseCoords D hDI ω = l) from rfl]
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hset, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hc : rt.phaseCoords D hDI (x, w) = l ∧ (x, w) ∈ E
  · have hinner : (rt.innerPhaseLaw B hpos hE D K).mass (x, w) =
        (rt.innerLaw B hpos hE).mass x * (rt.rootLaw B hpos D K x).mass w := by
      change (rt.phaseLaw B hpos D K (rt.innerLaw B hpos hE)).mass (x, w) = _
      exact rt.phaseLaw_mass B hpos D K (rt.innerLaw B hpos hE) x w
    simp only [hc, if_true]
    rw [hinner, rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x w]
  · simp [hc]

lemma acceptedMass_phaseFiber_inter_event_eq_oldDataSum {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (rdata0 : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (E : Finset (rt.Sample U))
    (hEevent : ∀ (x : ↥rt.I → U) (w w' : ↥rt.R → U),
      rt.SameOtherBlocks r1 r2 w w' → ((x, w) ∈ E ↔ (x, w') ∈ E)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ E) =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l ∧
              (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0) := by
  classical
  rw [rt.acceptedMass_phaseFiber_inter_event_eq_xw]
  apply Finset.sum_congr rfl
  intro x _
  let A := (rt.innerLaw B hpos hE).mass x
  let C := rt.acceptanceProductOfInner B hpos D hDI K h l x
  have hx :
      (∑ w : ↥rt.R → U,
        if rt.phaseCoords D hDI (x, w) = l ∧ (x, w) ∈ E then
          A * (rt.rootLaw B hpos D K x).mass w * C
        else 0) =
      A * (C * ∑ w : ↥rt.R → U,
        (rt.rootLaw B hpos D K x).mass w *
          ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
           (if (x, w) ∈ E then 1 else 0))) := by
    have hterm : ∀ w : ↥rt.R → U,
        (if rt.phaseCoords D hDI (x, w) = l ∧ (x, w) ∈ E then
          A * (rt.rootLaw B hpos D K x).mass w * C
        else 0) =
        A * (C * ((rt.rootLaw B hpos D K x).mass w *
          ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
           (if (x, w) ∈ E then 1 else 0)))) := by
      intro w
      by_cases hP : rt.phaseCoords D hDI (x, w) = l <;>
      by_cases hw : (x, w) ∈ E <;> simp [hP, hw]
      ring
    calc
      (∑ w : ↥rt.R → U,
          if rt.phaseCoords D hDI (x, w) = l ∧ (x, w) ∈ E then
            A * (rt.rootLaw B hpos D K x).mass w * C
          else 0)
          = ∑ w : ↥rt.R → U,
              A * (C * ((rt.rootLaw B hpos D K x).mass w *
                ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
                 (if (x, w) ∈ E then 1 else 0)))) := by
            apply Finset.sum_congr rfl
            intro w _
            exact hterm w
      _ = A * ∑ w : ↥rt.R → U,
              C * ((rt.rootLaw B hpos D K x).mass w *
                ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
                 (if (x, w) ∈ E then 1 else 0))) := by
            rw [← Finset.mul_sum]
      _ = A * (C * ∑ w : ↥rt.R → U,
              (rt.rootLaw B hpos D K x).mass w *
                ((if rt.phaseCoords D hDI (x, w) = l then 1 else 0) *
                 (if (x, w) ∈ E then 1 else 0))) := by
            rw [← Finset.mul_sum]
  rw [hx]
  have hroot := rt.rootLaw_oldDataEvent_sum (D := D) (hDI := hDI)
    B hpos K x r1 r2 h12 hU rdata0 l E hEevent
  rw [hroot]
  have hC :
      C * (∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
          ((if rt.phaseCoords D hDI
              (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) *
           (if (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then 1 else 0))) =
      ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
          (if rt.phaseCoords D hDI
              (rt.assemble hU r1 r2 x g rdata0).1 = l ∧
            (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then C else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hP : rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x g rdata0).1 = l <;>
    by_cases hg : (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E <;>
    simp [hP, hg]
    ring
  rw [hC]

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_liftedFiber_inter_event
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI)
    (E : Finset (rt.Sample U))
    (hEevent : ∀ (x : ↥rt.I → U) (w w' : ↥rt.R → U),
      rt.SameOtherBlocks r1 r2 w w' → ((x, w) ∈ E ↔ (x, w') ∈ E)) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩ rt.oldEventLift E Uset yI) =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l ∧
              (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0) := by
  classical
  rw [rt.extendedAcceptedMass_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let C : ℝ :=
    if rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l ∧
        (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E then
      rt.acceptanceProductOfInner B hpos D hDI K h l x else 0
  have hconst : ∀ rdata : rt.ResampleData U Uset yI,
      (if rt.assemble hU r1 r2 x g rdata ∈
          rt.liftedFiber D hDI Uset yI l ∩ rt.oldEventLift E Uset yI then
        rt.acceptanceProduct B hpos D hDI K h l
          (rt.assemble hU r1 r2 x g rdata).1 else 0) = C := by
    intro rdata
    have hcoords := rt.phaseCoords_assemble_indep (hDI := hDI) hU r1 r2 x g rdata rdata0
    have hsample : (rt.assemble hU r1 r2 x g rdata).1 =
        (x, (rt.assemble hU r1 r2 x g rdata).1.2) := rfl
    have hset : rt.liftedFiber D hDI Uset yI l ∩ rt.oldEventLift E Uset yI =
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.phaseCoords D hDI s.1 = l ∧ s.1 ∈ E) := by
      ext s
      simp [liftedFiber, oldEventLift]
    have hmem : rt.assemble hU r1 r2 x g rdata ∈
        rt.liftedFiber D hDI Uset yI l ∩ rt.oldEventLift E Uset yI ↔
        rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 = l ∧
          (x, (rt.assemble hU r1 r2 x g rdata).1.2) ∈ E := by
      rw [hset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsample]
    have hacc : rt.acceptanceProduct B hpos D hDI K h l
        (rt.assemble hU r1 r2 x g rdata).1 =
        rt.acceptanceProductOfInner B hpos D hDI K h l x := by
      change rt.acceptanceProduct B hpos D hDI K h l
        (x, (rt.assemble hU r1 r2 x g rdata).1.2) = _
      exact rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x _
    have hEeq : (x, (rt.assemble hU r1 r2 x g rdata).1.2) ∈ E ↔
        (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E :=
      hEevent x _ _ (rt.assemble_sameOtherBlocks hU r1 r2 x g rdata rdata0)
    by_cases hc : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 = l
    · have hc0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l := by
        rw [← hcoords]
        exact hc
      by_cases hw : (x, (rt.assemble hU r1 r2 x g rdata).1.2) ∈ E
      · have hw0 : (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∈ E := hEeq.mp hw
        simp [hmem, hc, hc0, hw, hw0, C, hacc]
      · have hw0 : (x, (rt.assemble hU r1 r2 x g rdata0).1.2) ∉ E := by
          intro h
          exact hw (hEeq.mpr h)
        simp [hmem, hc, hc0, hw, hw0, C, hacc]
    · have hc0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 ≠ l := by
        intro hc0
        apply hc
        rw [hcoords]
        exact hc0
      simp [hmem, hc, hc0, C]
  have hsum_rdata : (∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata *
          (if rt.assemble hU r1 r2 x g rdata ∈
              rt.liftedFiber D hDI Uset yI l ∩ rt.oldEventLift E Uset yI then
            rt.acceptanceProduct B hpos D hDI K h l
              (rt.assemble hU r1 r2 x g rdata).1 else 0)) =
      ∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata * C := by
    apply Finset.sum_congr rfl
    intro rdata _
    rw [hconst rdata]
  rw [hsum_rdata, ← Finset.sum_mul,
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).sum_mass, one_mul]

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass
    {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI)
    (E : Finset (rt.Sample U))
    (hEevent : ∀ (x : ↥rt.I → U) (w w' : ↥rt.R → U),
      rt.SameOtherBlocks r1 r2 w w' → ((x, w) ∈ E ↔ (x, w') ∈ E)) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩ rt.oldEventLift E Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ E) := by
  rw [rt.extendedAcceptedMass_liftedFiber_inter_event (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn l rdata0 E hEevent]
  rw [rt.acceptedMass_phaseFiber_inter_event_eq_oldDataSum (D := D) (hDI := hDI)
    B hpos hE K h r1 r2 h12 hU rdata0 l E hEevent]

end LeafRootedTree

end LeafCondition
