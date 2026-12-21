import LeafCondition.PhaseNoPairMarginal
import LeafCondition.PhaseAcceptedOldRecovery
import LeafCondition.PhaseCollisionBounds

/-! # The extended law's old-component marginal

The extended law extends the current phase by resampling the selected roots
`r1, r2`.  Since the retained coordinates `(X_D, W_{I\setminus D})` do not see
`r1, r2` and the old-component root blocks are kept in the other-block product,
the extended law has the same marginal on `(X, W_{I\setminus D})` as the
current inner phase law.  This file proves the relevant fixed-`x` marginals.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 1000000 in
lemma extendedKernelLaw_map_X
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map (fun s : rt.ExtSample U Uset yI => s.1.1) =
      FinProb.pure x := by
  classical
  change (FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2)
      (fun g => FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn x g))).map
      (fun s : rt.ExtSample U Uset yI => s.1.1) = FinProb.pure x
  rw [FinProb.map_bind]
  have hconst : ∀ g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U,
      ((rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn x g).map
          (fun rdata => rt.assemble hU r1 r2 x g rdata)).map
          (fun s : rt.ExtSample U Uset yI => s.1.1) =
        FinProb.pure x := by
    intro g
    rw [FinProb.map_map]
    have hcomp : (fun s : rt.ExtSample U Uset yI => s.1.1) ∘
        (fun rdata => rt.assemble hU r1 r2 x g rdata) = fun _ => x := by
      funext rdata
      rfl
    rw [hcomp]
    ext b
    simp [FinProb.map_const_mass, FinProb.pure_apply, eq_comm]
  simp only [hconst]
  ext b
  rw [FinProb.bind_apply]
  by_cases hb : x = b
  · subst hb
    simp [(rt.otherBlockLaw B hpos D K x r1 r2).sum_mass]
  · simp [hb]

set_option maxHeartbeats 1000000 in
lemma extendedKernelLaw_map_restrictRset_old
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (hyD : yI.1 ∈ D)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D) s.1.2) =
      (rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U => rt.restrictRset (rt.I \ D) w) := by
  classical
  let e := rt.componentRsetEquivRset (U := U) D
  have hrest := rt.extendedKernelLaw_map_componentRset_eq_rootLaw_of_parent_mem_pending
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    (D' := D) hyD hr1 hr2 x
  have h2 : ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => e (rt.restrictRset (rt.I \ D) s.1.2))).map
        e.symm =
      ((rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U => e (rt.restrictRset (rt.I \ D) w))).map e.symm := by
    rw [hrest]
  have hL : ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => e (rt.restrictRset (rt.I \ D) s.1.2))).map
        e.symm =
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D) s.1.2) := by
    rw [show (fun s : rt.ExtSample U Uset yI =>
        e (rt.restrictRset (rt.I \ D) s.1.2)) =
        (⇑e ∘ fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D) s.1.2) from rfl]
    rw [← FinProb.map_map]
    exact LeafCondition.map_equiv_map_equiv_symm e
      ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D) s.1.2))
  have hR : ((rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U => e (rt.restrictRset (rt.I \ D) w))).map e.symm =
      (rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U => rt.restrictRset (rt.I \ D) w) := by
    rw [show (fun w : ↥rt.R → U => e (rt.restrictRset (rt.I \ D) w)) =
        (⇑e ∘ fun w : ↥rt.R → U => rt.restrictRset (rt.I \ D) w) from rfl]
    rw [← FinProb.map_map]
    exact LeafCondition.map_equiv_map_equiv_symm e
      ((rt.rootLaw B hpos D K x).map (fun w : ↥rt.R → U => rt.restrictRset (rt.I \ D) w))
  rw [hL, hR] at h2
  exact h2

set_option maxHeartbeats 1500000 in
lemma extendedKernelLaw_mass_eq_zero_of_X_ne
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U)
    (s : rt.ExtSample U Uset yI) (hs : s.1.1 ≠ x) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).mass s = 0 := by
  classical
  change (FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2)
      (fun g => FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn x g))).mass s = 0
  rw [FinProb.bind_apply]
  apply Finset.sum_eq_zero
  intro g _
  rw [FinProb.map_apply]
  have hzero : (∑ rdata : rt.ResampleData U Uset yI,
      if rt.assemble hU r1 r2 x g rdata = s then
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn x g).mass rdata else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro rdata _
    by_cases hA : rt.assemble hU r1 r2 x g rdata = s
    · exfalso
      apply hs
      rw [← hA]
      rfl
    · simp [hA]
  rw [hzero, mul_zero]

set_option maxHeartbeats 2000000 in
lemma extendedKernelLaw_map_oldData
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (hyD : yI.1 ∈ D)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.restrictRset (rt.I \ D) s.1.2)) =
      (rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U => (x, rt.restrictRset (rt.I \ D) w)) := by
  classical
  have hjoint : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.restrictRset (rt.I \ D) s.1.2)) =
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI =>
          (x, rt.restrictRset (rt.I \ D) s.1.2)) := by
    ext p
    rcases p with ⟨a, r⟩
    rw [FinProb.map_apply, FinProb.map_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s.1.1 = x
    · simp [hs, Prod.ext_iff]
    · have hm := rt.extendedKernelLaw_mass_eq_zero_of_X_ne B hpos hE D hDI K h δ τ
        c0 hphase hU uI yI huU hyB r1 r2 hn x s hs
      simp [hm]
  rw [hjoint]
  have hcomp : (fun s : rt.ExtSample U Uset yI =>
        (x, rt.restrictRset (rt.I \ D) s.1.2)) =
      (fun r : ↥(rt.Rset (rt.I \ D)) → U => (x, r)) ∘
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D) s.1.2) := by
    funext s
    rfl
  rw [hcomp, ← FinProb.map_map]
  rw [rt.extendedKernelLaw_map_restrictRset_old B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 h12 hn hyD hr1 hr2 x]
  rw [FinProb.map_map]
  rfl

set_option maxHeartbeats 2000000 in
lemma extendedLaw_map_oldData_eq_innerPhaseLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (hyD : yI.1 ∈ D)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.restrictRset (rt.I \ D) s.1.2)) =
      (rt.innerPhaseLaw B hpos hE D K).map
        (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D) ω.2)) := by
  classical
  rw [rt.extendedLaw_eq_bind_extendedKernelLaw]
  rw [FinProb.map_bind]
  have hK : ∀ x : ↥rt.I → U,
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn x).map
          (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.restrictRset (rt.I \ D) s.1.2)) =
        (rt.rootLaw B hpos D K x).map
          (fun w : ↥rt.R → U => (x, rt.restrictRset (rt.I \ D) w)) := by
    intro x
    exact rt.extendedKernelLaw_map_oldData B hpos hE D hDI K h δ τ c0 hphase hU
      uI yI huU hyB r1 r2 h12 hn hyD hr1 hr2 x
  simp_rw [hK]
  have hrhs : (rt.innerPhaseLaw B hpos hE D K).map
        (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D) ω.2)) =
      (rt.innerLaw B hpos hE).bind
        (fun x : ↥rt.I → U =>
          (rt.rootLaw B hpos D K x).map
            (fun w : ↥rt.R → U => (x, rt.restrictRset (rt.I \ D) w))) := by
    change (FinProb.bind (rt.innerLaw B hpos hE)
        (fun x : ↥rt.I → U =>
          (rt.rootLaw B hpos D K x).map
            (fun w : ↥rt.R → U => (x, w)))).map
        (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D) ω.2)) =
      (rt.innerLaw B hpos hE).bind
        (fun x : ↥rt.I → U =>
          (rt.rootLaw B hpos D K x).map
            (fun w : ↥rt.R → U => (x, rt.restrictRset (rt.I \ D) w)))
    rw [FinProb.map_bind]
    congr 1
    funext x
    rw [FinProb.map_map]
    rfl
  exact hrhs.symm

set_option maxHeartbeats 1000000 in
lemma blockDist_inr_eq_of_agree_on_D
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
  {x1 x2 : ↥rt.I → U} (hxy : ∀ v : ↥rt.I, v.1 ∈ D → x1 v = x2 v)
    (r : ↥(rt.Rset D)) :
    rt.blockDist B hpos D K x1 (Sum.inr r) =
      rt.blockDist B hpos D K x2 (Sum.inr r) := by
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R D r.2⟩
  have hrD : (rt.rootParent rRoot).1 ∈ D :=
    rt.rootParent_mem_of_mem_Rset (r := rRoot) r.2
  have hxp : x1 (rt.rootParent rRoot) = x2 (rt.rootParent rRoot) :=
    hxy (rt.rootParent rRoot) hrD
  have hbx : rt.blockDist B hpos D K x1 (Sum.inr r) =
      (hostStep B hpos (x1 (rt.rootParent rRoot))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a) := rfl
  have hby : rt.blockDist B hpos D K x2 (Sum.inr r) =
      (hostStep B hpos (x2 (rt.rootParent rRoot))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a) := rfl
  rw [hbx, hby, hxp]

set_option maxHeartbeats 1000000 in
lemma extendedKernel_eq_of_agree_on_D
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {x1 x2 : ↥rt.I → U} (hxy : ∀ v : ↥rt.I, v.1 ∈ D → x1 v = x2 v)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x1 g =
      rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x2 g := by
  have hb : rt.bOf hyB x1 = rt.bOf hyB x2 := by
    unfold bOf
    exact hxy ⟨yI.1, rt.Bset_subset_I Uset hyB⟩ (rt.component_Bset_subset_D hU hyB)
  unfold extendedKernel
  simp only [hb]

set_option maxHeartbeats 1000000 in
lemma extendedKernel_eq_of_agree_oldBlocks
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U}
    (hgg : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1}, g1 b.1 = g2 b.1)
    (x : ↥rt.I → U) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g1 =
      rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g2 := by
  classical
  have hUsub : Uset ⊆ rt.I \ D := rt.component_subset_I_sdiff hU
  have hOld : rt.oldBlocksInRootBlockPred D D (rt.oldBlockIdx hU r1 r2).1 := by
    show (rt.oldBlockIdx hU r1 r2).1 ∈
      rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    have hw' : w.1 ∈ rt.Rset Uset := by
      have hwB : w ∈ rt.rootBlock Uset := by
        have hw0 := hw
        change w ∈ rt.rootBlockIndex D
          (Sum.inl (⟨Uset, hU⟩ : ↥(rt.components D))) at hw0
        change w ∈ rt.rootBlock Uset at hw0
        exact hw0
      exact (Finset.mem_filter.mp hwB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rt.Rset_mono hUsub hw'⟩
  have hf : rt.fOf hU r1 r2 g1 = rt.fOf hU r1 r2 g2 := by
    unfold fOf
    rw [hgg ⟨rt.oldBlockIdx hU r1 r2, hOld⟩]
  unfold extendedKernel
  simp only [hf]

set_option maxHeartbeats 1500000 in
lemma otherBlockLaw_newRoots_marginal_eq_of_agree_on_D
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {x1 x2 : ↥rt.I → U} (hxy : ∀ v : ↥rt.I, v.1 ∈ D → x1 v = x2 v)
    (r1 r2 : ↥(rt.Rset D)) :
    let isNew : rt.OtherBlockIndex D r1 r2 → Prop :=
      fun b => match b.1 with | Sum.inl _ => False | Sum.inr _ => True
    let evalNew : ((b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U) →
        ({r : ↥(rt.Rset D) // r ≠ r1 ∧ r ≠ r2} → U) :=
      fun g r =>
        g ⟨Sum.inr r.1, by simp [r.2.1], by simp [r.2.2]⟩
          ⟨⟨r.1.1, rt.Rset_subset_R D r.1.2⟩,
            (rt.mem_rootBlockIndex_inr D r.1 ⟨r.1.1, rt.Rset_subset_R D r.1.2⟩).mpr rfl⟩
    (rt.otherBlockLaw B hpos D K x1 r1 r2).map evalNew
    = (rt.otherBlockLaw B hpos D K x2 r1 r2).map evalNew := by
  classical
  intro isNew
  intro evalNew
  let evalNew' : ((s : {b : rt.OtherBlockIndex D r1 r2 // isNew b}) →
      ↥(rt.rootBlockIndex D s.1.1) → U) →
      ({r : ↥(rt.Rset D) // r ≠ r1 ∧ r ≠ r2} → U) :=
    fun h r =>
      h ⟨⟨Sum.inr r.1, by simp [r.2.1], by simp [r.2.2]⟩, by simp [isNew]⟩
        ⟨⟨r.1.1, rt.Rset_subset_R D r.1.2⟩,
          (rt.mem_rootBlockIndex_inr D r.1 ⟨r.1.1, rt.Rset_subset_R D r.1.2⟩).mpr rfl⟩
  have heval : evalNew = (fun g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U => evalNew' (fun s => g s.1)) := by
    funext g r
    rfl
  have hmarg : ∀ x : ↥rt.I → U,
      (rt.otherBlockLaw B hpos D K x r1 r2).map evalNew
        = (FinProb.pi (fun s : {b : rt.OtherBlockIndex D r1 r2 // isNew b} =>
            rt.blockDist B hpos D K x s.1.1)).map evalNew' := by
    intro x
    unfold otherBlockLaw
    rw [heval]
    rw [LeafCondition.pi_map_pred (p := fun b : rt.OtherBlockIndex D r1 r2 =>
        rt.blockDist B hpos D K x b.1) (P := isNew) (g := evalNew')]
  rw [hmarg x1, hmarg x2]
  have hpi : FinProb.pi (fun s : {b : rt.OtherBlockIndex D r1 r2 // isNew b} =>
      rt.blockDist B hpos D K x1 s.1.1) =
      FinProb.pi (fun s : {b : rt.OtherBlockIndex D r1 r2 // isNew b} =>
        rt.blockDist B hpos D K x2 s.1.1) := by
    apply LeafCondition.pi_congr
    intro s
    rcases s with ⟨⟨b, hb⟩, hs⟩
    cases b with
    | inl J => simp [isNew] at hs
    | inr r =>
        simpa using rt.blockDist_inr_eq_of_agree_on_D B hpos D K hxy r
  rw [hpi]

lemma mem_Rset_D_not_mem_Rset_sdiff {D : Finset V} (r : ↥(rt.Rset D)) :
    r.1 ∉ rt.Rset (rt.I \ D) := by
  intro hr
  obtain ⟨_, v, hvD, hvr⟩ := rt.mem_Rset.mp r.2
  obtain ⟨_, v', hv', hv'r⟩ := rt.mem_Rset.mp hr
  obtain ⟨n, _hnadj, hnuniq⟩ := rt.exists_unique_root_nbr (rt.Rset_subset_R D r.2)
  have hv_eq : v = n := hnuniq v hvr.symm
  have hv'_eq : v' = n := hnuniq v' hv'r.symm
  have hvv : v = v' := hv_eq.trans hv'_eq.symm
  rw [hvv] at hvD
  exact (Finset.mem_sdiff.mp hv').2 hvD

noncomputable def oldBlockSplitEquiv (D : Finset V) (r1 r2 : ↥(rt.Rset D)) :
    {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1} ≃
      {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D b} where
  toFun := fun b => ⟨b.1.1, b.2⟩
  invFun := fun b => by
    classical
    have h1 : b.1 ≠ Sum.inr r1 := by
      intro hb
      have hmem : (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) ∈
          rt.rootBlockIndex D b.1 := by
        rw [hb]
        exact (rt.mem_rootBlockIndex_inr D r1
          ⟨r1.1, rt.Rset_subset_R D r1.2⟩).mpr rfl
      have h := (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)) b.1).mp
        b.2 _ hmem
      exact rt.mem_Rset_D_not_mem_Rset_sdiff r1 (Finset.mem_filter.mp h).2
    have h2 : b.1 ≠ Sum.inr r2 := by
      intro hb
      have hmem : (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) ∈
          rt.rootBlockIndex D b.1 := by
        rw [hb]
        exact (rt.mem_rootBlockIndex_inr D r2
          ⟨r2.1, rt.Rset_subset_R D r2.2⟩).mpr rfl
      have h := (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)) b.1).mp
        b.2 _ hmem
      exact rt.mem_Rset_D_not_mem_Rset_sdiff r2 (Finset.mem_filter.mp h).2
    exact ⟨⟨b.1, h1, h2⟩, b.2⟩
  left_inv := fun b => by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := fun b => by
    apply Subtype.ext
    rfl

set_option maxHeartbeats 1500000 in
lemma otherBlockLaw_mass_split
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    let P : rt.OtherBlockIndex D r1 r2 → Prop :=
      fun b => rt.oldBlocksInRootBlockPred D D b.1
    (rt.otherBlockLaw B hpos D K x r1 r2).mass g =
      (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x b.1.1)).mass (fun b => g b.1) *
        (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
          rt.blockDist B hpos D K x b.1.1)).mass (fun b => g b.1) := by
  classical
  intro P
  let X : rt.OtherBlockIndex D r1 r2 → Type _ :=
    fun b => ↥(rt.rootBlockIndex D b.1) → U
  let e := LeafCondition.piSplitPred (X := X) P
  have hg : g = e.symm (e g) := (e.symm_apply_apply g).symm
  unfold otherBlockLaw
  conv_lhs => rw [hg]
  have h := LeafCondition.pi_mass_piSplitPred (fun b : rt.OtherBlockIndex D r1 r2 =>
      rt.blockDist B hpos D K x b.1) P (e g).1 (e g).2
  simpa [e, LeafCondition.piSplitPred] using h

set_option maxHeartbeats 1500000 in
lemma newBlockPi_eq_of_agree_on_D
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {x1 x2 : ↥rt.I → U} (hxy : ∀ v : ↥rt.I, v.1 ∈ D → x1 v = x2 v)
    (r1 r2 : ↥(rt.Rset D)) :
    let P : rt.OtherBlockIndex D r1 r2 → Prop :=
      fun b => rt.oldBlocksInRootBlockPred D D b.1
    FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
        rt.blockDist B hpos D K x1 b.1.1) =
      FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
        rt.blockDist B hpos D K x2 b.1.1) := by
  classical
  intro P
  apply LeafCondition.pi_congr
  intro b
  rcases b with ⟨⟨b0, hb⟩, hnot⟩
  cases b0 with
  | inl J =>
      exfalso
      apply hnot
      show (Sum.inl J : rt.BlockIndex D) ∈
        rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))
      rw [rt.mem_oldBlocksContainedIn]
      intro w hw
      have hwR : w.1 ∈ rt.Rset J.1 := by
        have hwB : w ∈ rt.rootBlock J.1 := by
          have hw0 := hw
          change w ∈ rt.rootBlockIndex D (Sum.inl J) at hw0
          change w ∈ rt.rootBlock J.1 at hw0
          exact hw0
        exact (Finset.mem_filter.mp hwB).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rt.Rset_mono (rt.component_subset_I_sdiff J.2) hwR⟩
  | inr r =>
      exact rt.blockDist_inr_eq_of_agree_on_D B hpos D K hxy r

set_option maxHeartbeats 1500000 in
lemma rootLaw_map_restrictRset_old_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (hn : 0 < B.n)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset (rt.I \ D)) =
      (FinProb.pi (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInRootBlockPred D D b} =>
        rt.blockDist B hpos D K x b.1)).map
        (fun y => rt.oldBlockAssemble B hn D D y) := by
  classical
  rw [rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := rt.I \ D) K x]
  let P : rt.BlockIndex D → Prop := fun b => rt.oldBlocksInRootBlockPred D D b
  have hcongr : ∀ z : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U),
      rt.restrictRset (rt.I \ D)
          ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm z) =
        rt.oldBlockAssemble B hn D D (fun b : {b : rt.BlockIndex D // P b} => z b.1) := by
    intro z
    unfold oldBlockAssemble
    let z' : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :=
      rt.extendBlockSet B hn D (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)))
        (fun b : {b : rt.BlockIndex D //
            b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))} => z b.1)
    have h := rt.restrict_blockEquiv_symm_congr_union (D := D) (D' := D)
      (le_refl D) (z := z) (z' := z') ?_
    · simpa [z', P] using h
    · intro b hb
      unfold z' extendBlockSet
      rw [dif_pos hb]
  rw [show (fun z => rt.restrictRset (rt.I \ D)
      ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z)) =
      (fun z => rt.oldBlockAssemble B hn D D
        (fun b : {b : rt.BlockIndex D // P b} => z b.1)) from funext hcongr]
  exact LeafCondition.pi_map_pred
    (p := fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)
    (P := P)
    (g := fun y => rt.oldBlockAssemble B hn D D y)

set_option maxHeartbeats 2000000 in
lemma innerPhaseLaw_map_oldData_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (hn : 0 < B.n) :
    (rt.innerPhaseLaw B hpos hE D K).map
        (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D) ω.2)) =
      (rt.innerLaw B hpos hE).bind (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).map
          (fun y => (x, rt.oldBlockAssemble B hn D D y))) := by
  classical
  change (FinProb.bind (rt.innerLaw B hpos hE) (fun x : ↥rt.I → U =>
      (rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U => (x, w)))).map
      (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D) ω.2)) = _
  rw [FinProb.map_bind]
  congr 1
  funext x
  rw [FinProb.map_map]
  change (rt.rootLaw B hpos D K x).map
      (fun w : ↥rt.R → U => (x, rt.restrictRset (rt.I \ D) w)) =
    (FinProb.pi (fun b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b} =>
      rt.blockDist B hpos D K x b.1)).map
      (fun y => (x, rt.oldBlockAssemble B hn D D y))
  have hcomp : (fun w : ↥rt.R → U =>
      (x, rt.restrictRset (rt.I \ D) w)) =
      (fun r : ↥(rt.Rset (rt.I \ D)) → U => (x, r)) ∘
        (fun w : ↥rt.R → U => rt.restrictRset (rt.I \ D) w) := rfl
  rw [hcomp, ← FinProb.map_map]
  rw [rt.rootLaw_map_restrictRset_old_eq B hpos D K hn x]
  rw [FinProb.map_map]
  rfl

noncomputable def combineW (D : Finset V)
    (wD : ↥(rt.Rset D) → U) (wID : ↥(rt.Rset (rt.I \ D)) → U) : ↥rt.R → U :=
  fun r =>
    if h : r.1 ∈ rt.Rset D then wD ⟨r.1, h⟩
    else wID ⟨r.1, by
      have hR : r.1 ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by
        rw [rt.Rset_union_sdiff D]
        exact r.2
      exact (Finset.mem_union.mp hR).resolve_left h⟩

lemma restrictRset_D_combineW (D : Finset V)
    (wD : ↥(rt.Rset D) → U) (wID : ↥(rt.Rset (rt.I \ D)) → U) :
    rt.restrictRset D (rt.combineW D wD wID) = wD := by
  funext r
  unfold combineW restrictRset
  dsimp only
  rw [dif_pos r.2]

lemma restrictRset_ID_combineW (D : Finset V)
    (wD : ↥(rt.Rset D) → U) (wID : ↥(rt.Rset (rt.I \ D)) → U) :
    rt.restrictRset (rt.I \ D) (rt.combineW D wD wID) = wID := by
  funext r
  unfold combineW restrictRset
  dsimp only
  have hnot : ¬ (r.1 ∈ rt.Rset D) := by
    intro hD
    exact rt.mem_Rset_D_not_mem_Rset_sdiff ⟨r.1, hD⟩ r.2
  rw [dif_neg hnot]

lemma combineW_restrictRset (D : Finset V) (w : ↥rt.R → U) :
    rt.combineW D (rt.restrictRset D w) (rt.restrictRset (rt.I \ D) w) = w := by
  funext r
  unfold combineW restrictRset
  dsimp only
  by_cases h : r.1 ∈ rt.Rset D
  · rw [dif_pos h]
  · rw [dif_neg h]

lemma not_old_of_mem_Rset (D : Finset V) (r : ↥(rt.Rset D)) :
    ¬ rt.oldBlocksInRootBlockPred D D (Sum.inr r) := by
  intro h
  have hmem : (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∈
      rt.rootBlockIndex D (Sum.inr r) :=
    (rt.mem_rootBlockIndex_inr D r
      ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl
  have h' := (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))
    (Sum.inr r)).mp h _ hmem
  exact rt.mem_Rset_D_not_mem_Rset_sdiff r (Finset.mem_filter.mp h').2

noncomputable def newW
    (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    {Uset : Finset V} {yI : ↥rt.I}
    (z : (b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1}) →
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (rdata : rt.ResampleData U Uset yI) : ↥(rt.Rset D) → U := by
  classical
  exact fun r =>
    if h1 : r = r1 then rdata.2.1
    else if h2 : r = r2 then rdata.2.2
    else
      z ⟨⟨Sum.inr r, by simp [h1], by simp [h2]⟩, rt.not_old_of_mem_Rset D r⟩
        ⟨⟨r.1, rt.Rset_subset_R D r.2⟩,
          (rt.mem_rootBlockIndex_inr D r
            ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl⟩

set_option maxHeartbeats 2000000 in
lemma assemble_restrictRset_old_eq_of_agree_old
    (B : BipartiteHost U) (hn : 0 < B.n)
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (yI : ↥rt.I)
    (g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hg : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1}, g1 b.1 = g2 b.1)
    (rdata1 rdata2 : rt.ResampleData U Uset yI) :
    rt.restrictRset (rt.I \ D) (rt.assemble hU r1 r2 x g1 rdata1).1.2 =
      rt.restrictRset (rt.I \ D) (rt.assemble hU r1 r2 x g2 rdata2).1.2 := by
  classical
  have hr1_not : r1.1 ∉ rt.Rset (rt.I \ D) := by
    intro hr
    obtain ⟨_, v, hvD, hvr⟩ := rt.mem_Rset.mp r1.2
    obtain ⟨_, v', hv', hv'r⟩ := rt.mem_Rset.mp hr
    obtain ⟨n, _hnadj, hnuniq⟩ := rt.exists_unique_root_nbr (rt.Rset_subset_R D r1.2)
    have hv_eq : v = n := hnuniq v hvr.symm
    have hv'_eq : v' = n := hnuniq v' hv'r.symm
    have hvv : v = v' := hv_eq.trans hv'_eq.symm
    rw [hvv] at hvD
    exact (Finset.mem_sdiff.mp hv').2 hvD
  have hr2_not : r2.1 ∉ rt.Rset (rt.I \ D) := by
    intro hr
    obtain ⟨_, v, hvD, hvr⟩ := rt.mem_Rset.mp r2.2
    obtain ⟨_, v', hv', hv'r⟩ := rt.mem_Rset.mp hr
    obtain ⟨n, _hnadj, hnuniq⟩ := rt.exists_unique_root_nbr (rt.Rset_subset_R D r2.2)
    have hv_eq : v = n := hnuniq v hvr.symm
    have hv'_eq : v' = n := hnuniq v' hv'r.symm
    have hvv : v = v' := hv_eq.trans hv'_eq.symm
    rw [hvv] at hvD
    exact (Finset.mem_sdiff.mp hv').2 hvD
  have hne1 : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D b},
      b.1 ≠ Sum.inr r1 := by
    intro b hb
    have hmem : (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) ∈
        rt.rootBlockIndex D b.1 := by
      rw [hb]
      exact (rt.mem_rootBlockIndex_inr D r1
        ⟨r1.1, rt.Rset_subset_R D r1.2⟩).mpr rfl
    have h := (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)) b.1).mp b.2
      _ hmem
    exact hr1_not (Finset.mem_filter.mp h).2
  have hne2 : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D b},
      b.1 ≠ Sum.inr r2 := by
    intro b hb
    have hmem : (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) ∈
        rt.rootBlockIndex D b.1 := by
      rw [hb]
      exact (rt.mem_rootBlockIndex_inr D r2
        ⟨r2.1, rt.Rset_subset_R D r2.2⟩).mpr rfl
    have h := (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)) b.1).mp b.2
      _ hmem
    exact hr2_not (Finset.mem_filter.mp h).2
  rw [rt.assemble_restrictRset_union_eq_oldBlockAssemble B hn (D := D) (D' := D)
      (le_refl D) hU r1 r2 x g1 rdata1,
    rt.assemble_restrictRset_union_eq_oldBlockAssemble B hn (D := D) (D' := D)
      (le_refl D) hU r1 r2 x g2 rdata2]
  apply congrArg (fun y => rt.oldBlockAssemble B hn D D y)
  funext b
  have hb1 := hne1 b
  have hb2 := hne2 b
  simp only [LeafCondition.LeafRootedTree.assembleFullBlock, hb1, hb2, dif_neg, not_false_eq_true]
  exact hg ⟨⟨b.1, hb1, hb2⟩, b.2⟩

set_option maxHeartbeats 1500000 in
lemma assemble_unselected_value
    {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    {r : ↥(rt.Rset D)} (hr1 : r ≠ r1) (hr2 : r ≠ r2) :
    (rt.assemble hU r1 r2 x g rdata).1.2
        ⟨r.1, rt.Rset_subset_R D r.2⟩ =
      g ⟨Sum.inr r, by simp [hr1], by simp [hr2]⟩
        ⟨⟨r.1, rt.Rset_subset_R D r.2⟩,
          (rt.mem_rootBlockIndex_inr D r
            ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl⟩ := by
  classical
  let rroot : ↥rt.R := ⟨r.1, rt.Rset_subset_R D r.2⟩
  let full : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U :=
    fun b =>
      if h1 : b = Sum.inr r1 then
        h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1)
      else if h2 : b = Sum.inr r2 then
        h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2)
      else g ⟨b, h1, h2⟩
  change ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm full) rroot = _
  rw [LeafCondition.blockEquiv_symm_apply]
  have hb : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rroot =
      Sum.inr r :=
    rt.blockOf_rootBlockIndex_eq_inr (r := r) rfl
  have hfull : full (Sum.inr r) =
      g ⟨Sum.inr r, by simp [hr1], by simp [hr2]⟩ := by
    funext z
    simp [full, hr1, hr2]
  have hstep := apply_of_eq_dep full hb
    ⟨rroot, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rroot⟩
  rw [hstep, hfull]
  have hsingle : ∀ a b : ↥(rt.rootBlockIndex D (Sum.inr r)), a = b := by
    intro a b
    apply Subtype.ext
    have ha := (rt.mem_rootBlockIndex_inr D r a.1).mp a.2
    have hb' := (rt.mem_rootBlockIndex_inr D r b.1).mp b.2
    rw [ha, hb']
  congr 1
  exact hsingle _ _


set_option maxHeartbeats 2000000 in
lemma assemble_restrictRset_D_eq
    {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (z : (b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1}) →
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (hg : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1}, g b.1 = z b) :
    rt.restrictRset D (rt.assemble hU r1 r2 x g rdata).1.2 =
      rt.newW D r1 r2 z rdata := by
  classical
  funext r
  unfold newW restrictRset
  dsimp only
  by_cases h1 : r = r1
  · subst r
    rw [dif_pos rfl]
    exact rt.assemble_selected_value_left hU r1 r2 x g rdata
  · by_cases h2 : r = r2
    · subst r
      rw [dif_neg (by intro h; exact h1 h), dif_pos rfl]
      have h12 : r1 ≠ r2 := by
        intro he
        exact h1 he.symm
      exact rt.assemble_selected_value_right hU r1 r2 h12 x g rdata
    · rw [dif_neg h1, dif_neg h2]
      rw [rt.assemble_unselected_value hU r1 r2 x g rdata h1 h2]
      let b : {b : rt.OtherBlockIndex D r1 r2 //
          ¬ rt.oldBlocksInRootBlockPred D D b.1} :=
        ⟨⟨Sum.inr r, by simp [h1], by simp [h2]⟩, rt.not_old_of_mem_Rset D r⟩
      rw [hg b]


lemma oldBlock_ne_sumInr (D : Finset V) (r : ↥(rt.Rset D))
    {b : rt.BlockIndex D} (hb : rt.oldBlocksInRootBlockPred D D b) :
    b ≠ Sum.inr r := by
  intro h
  have hmem : (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∈
      rt.rootBlockIndex D b := by
    rw [h]
    exact (rt.mem_rootBlockIndex_inr D r
      ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl
  have h' := (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)) b).mp hb
    _ hmem
  exact rt.mem_Rset_D_not_mem_Rset_sdiff r (Finset.mem_filter.mp h').2

noncomputable def oldBlockPart (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    (b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D b}) →
      ↥(rt.rootBlockIndex D b.1) → U :=
  fun b => g ((rt.oldBlockSplitEquiv D r1 r2).symm b).1

set_option maxHeartbeats 2000000 in
lemma assemble_restrictRset_old_eq_oldBlockPart
    (B : BipartiteHost U) (hn : 0 < B.n)
    {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.restrictRset (rt.I \ D) (rt.assemble hU r1 r2 x g rdata).1.2 =
      rt.oldBlockAssemble B hn D D (rt.oldBlockPart D r1 r2 g) := by
  classical
  rw [rt.assemble_restrictRset_union_eq_oldBlockAssemble B hn (D := D) (D' := D)
    (le_refl D) hU r1 r2 x g rdata]
  apply congrArg (fun y => rt.oldBlockAssemble B hn D D y)
  funext b
  have hb1 : b.1 ≠ Sum.inr r1 := rt.oldBlock_ne_sumInr D r1 b.2
  have hb2 : b.1 ≠ Sum.inr r2 := rt.oldBlock_ne_sumInr D r2 b.2
  unfold LeafCondition.LeafRootedTree.assembleFullBlock
  simp only [hb1, hb2, dif_neg, not_false_eq_true]
  unfold oldBlockPart
  congr 1

noncomputable def componentOldBlock (D : Finset V) {Uset : Finset V}
    (hU : Uset ∈ rt.components D) :
    {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D b} :=
  ⟨Sum.inl ⟨Uset, hU⟩, by
    show (Sum.inl ⟨Uset, hU⟩ : rt.BlockIndex D) ∈
      rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    have hwU : w.1 ∈ rt.Rset Uset :=
      (rt.mem_rootBlockIndex_inl D ⟨Uset, hU⟩ w).mp hw
    have hsub : Uset ⊆ rt.I \ D := rt.component_subset_I_sdiff hU
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rt.Rset_mono hsub hwU⟩⟩

set_option maxHeartbeats 2000000 in
lemma oldBlockAssemble_restrictRset_Uset
    (B : BipartiteHost U) (hn : 0 < B.n)
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (y : (b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D b}) →
        ↥(rt.rootBlockIndex D b.1) → U) :
    (fun r : ↥(rt.Rset Uset) =>
      rt.oldBlockAssemble B hn D D y
        ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff hU) r.2⟩) =
      (rt.rootBlockFunEquiv (U := U) Uset).symm
        (y (rt.componentOldBlock D hU)) := by
  classical
  have hsub : Uset ⊆ rt.I \ D := rt.component_subset_I_sdiff hU
  let y' : (b : {b : rt.BlockIndex D //
      b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))}) →
      ↥(rt.rootBlockIndex D b.1) → U := fun b => y ⟨b.1, b.2⟩
  have hcomp :
      (fun r : ↥(rt.Rset Uset) =>
        rt.oldBlockAssemble B hn D D y ⟨r.1, rt.Rset_mono hsub r.2⟩) =
      rt.restrictRset Uset
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm
          (rt.extendBlockSet B hn D
            (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)))
            y')) := by
    funext r
    unfold oldBlockAssemble restrictRset
    congr 1
  rw [hcomp]
  rw [rt.restrictRset_blockEquiv_symm_eq_rootBlockFunEquiv_symm (D := D) (J := Uset) hU]
  congr 1
  unfold extendBlockSet
  have hcond : (Sum.inl ⟨Uset, hU⟩ : rt.BlockIndex D) ∈
      rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D)) :=
    (rt.componentOldBlock D hU).2
  rw [dif_pos hcond]
  show y ⟨Sum.inl ⟨Uset, hU⟩, (rt.componentOldBlock D hU).2⟩ =
    y (rt.componentOldBlock D hU)
  rfl

set_option maxHeartbeats 1000000 in
lemma extendedKernel_eq_of_agree_fOf
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U}
    (hf : rt.fOf hU r1 r2 g1 = rt.fOf hU r1 r2 g2)
    (x : ↥rt.I → U) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g1 =
      rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g2 := by
  unfold extendedKernel
  simp only [hf]

noncomputable def restrictOldToUset (D : Finset V) {Uset : Finset V}
    (hU : Uset ∈ rt.components D)
    (wOld : ↥(rt.Rset (rt.I \ D)) → U) : ↥(rt.Rset Uset) → U :=
  fun r => wOld ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff hU) r.2⟩

noncomputable def extendedKernelF
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) (f : ↥(rt.Rset Uset) → U) :
    FinProb (rt.ResampleData U Uset yI) :=
  let b := rt.bOf hyB x
  if hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b) then
    rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b hF
  else
    rt.defaultResamplingLaw B hn Uset yI

noncomputable def extraKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (xD : ↥D → U) (wOld : ↥(rt.Rset (rt.I \ D)) → U) :
    FinProb (↥(rt.Rset D) → U) :=
  let xcan := rt.extendFromJ B hn D xD
  let f := rt.restrictOldToUset D hU wOld
  (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 //
      ¬ rt.oldBlocksInRootBlockPred D D b.1} =>
    rt.blockDist B hpos D K xcan b.1.1)).bind
    (fun z => (rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn xcan f).map
      (fun rdata => rt.newW D r1 r2 z rdata))


set_option maxHeartbeats 3000000 in
lemma extendedLaw_acceptedWeight_phaseFiber_atom_eq_inner
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (hyD : yI.1 ∈ D)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U) :
    let S : Finset (rt.Sample U) :=
      rt.phaseFiber D hDI l ∩
        Finset.univ.filter (fun ω : rt.Sample U => rt.localX J.2 ω v = a)
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
      (rt.acceptedWeight B hpos D hDI K h yI
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI => s.1 ∈ S)))
      = rt.acceptedMass B hpos hE D hDI K h l S := by
  classical
  intro S
  let proj : rt.ExtSample U Uset yI →
      (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) :=
    fun s => (s.1.1, rt.restrictRset (rt.I \ D) s.1.2)
  let projS : rt.Sample U →
      (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) :=
    fun ω => (ω.1, rt.restrictRset (rt.I \ D) ω.2)
  let pairCoords : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) →
      (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    fun p => fun sum =>
      Sum.elim (fun d : ↥D => p.1 ⟨d.1, hDI d.2⟩) (fun r => p.2 r) sum
  have hpc_ext : ∀ s : rt.ExtSample U Uset yI,
      rt.phaseCoords D hDI s.1 = pairCoords (proj s) := by
    intro s
    funext sum
    cases sum with
    | inl d => rfl
    | inr r => rfl
  have hpc_inner : ∀ ω : rt.Sample U,
      rt.phaseCoords D hDI ω = pairCoords (projS ω) := by
    intro ω
    funext sum
    cases sum with
    | inl d => rfl
    | inr r => rfl
  let G : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) → ℝ :=
    fun p =>
      (if pairCoords p = l ∧
          p.1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a then (1 : ℝ) else 0) *
        rt.acceptanceProductOfInner B hpos D hDI K h l p.1
  let H : Finset (rt.ExtSample U Uset yI) :=
    (Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
      (fun s : rt.ExtSample U Uset yI => s.1 ∈ S)
  have hpoint_ext : (rt.acceptedWeight B hpos D hDI K h yI H) =
      (fun s : rt.ExtSample U Uset yI => G (proj s)) := by
    funext s
    by_cases hs : s ∈ H
    · have hsS : s.1 ∈ S := (Finset.mem_filter.mp hs).2
      have hcoord : rt.phaseCoords D hDI s.1 = l :=
        rt.mem_phaseFiber.mp (Finset.mem_inter.mp hsS).1
      have hatom : rt.localX J.2 s.1 v = a :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hsS).2).2
      have hp : pairCoords (proj s) = l := by
        rw [← hpc_ext s]
        exact hcoord
      have hpa : (proj s).1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a := by
        change s.1.1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a
        exact hatom
      unfold acceptedWeight
      rw [if_pos hs, one_mul]
      rw [show G (proj s) = rt.acceptanceProductOfInner B hpos D hDI K h l
          (proj s).1 by simp [G, hp, hpa]]
      rw [hcoord, rt.acceptanceProduct_eq_ofInner]
    · have hnot : ¬ (pairCoords (proj s) = l ∧
          (proj s).1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a) := by
        intro hc
        apply hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine Finset.mem_inter.mpr ⟨rt.mem_phaseFiber.mpr ?_, ?_⟩
        · rw [hpc_ext s]
          exact hc.1
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change s.1.1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a
          exact hc.2
      unfold acceptedWeight
      rw [if_neg hs, zero_mul]
      have hG0 : G (proj s) = 0 := by simp [G, hnot]
      rw [hG0]
  have hpoint_inner : (fun ω : rt.Sample U => G (projS ω)) =
      (fun ω : rt.Sample U =>
        (if ω ∈ S then (1 : ℝ) else 0) *
          rt.acceptanceProduct B hpos D hDI K h l ω) := by
    funext ω
    by_cases hω : ω ∈ S
    · have hcoord : rt.phaseCoords D hDI ω = l :=
        rt.mem_phaseFiber.mp (Finset.mem_inter.mp hω).1
      have hatom : rt.localX J.2 ω v = a :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hω).2).2
      have hp : pairCoords (projS ω) = l := by
        rw [← hpc_inner ω]
        exact hcoord
      have hpa : (projS ω).1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a := by
        change ω.1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a
        exact hatom
      have hG : G (projS ω) = rt.acceptanceProductOfInner B hpos D hDI K h l
          (projS ω).1 := by simp [G, hp, hpa]
      rw [hG, show (projS ω).1 = ω.1 from rfl, rt.acceptanceProduct_eq_ofInner]
      simp [hω]
    · have hnot : ¬ (pairCoords (projS ω) = l ∧
          (projS ω).1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a) := by
        intro hc
        apply hω
        refine Finset.mem_inter.mpr ⟨rt.mem_phaseFiber.mpr ?_, ?_⟩
        · rw [hpc_inner ω]
          exact hc.1
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change ω.1 ⟨v.1, rt.component_subset_I J.2 v.2⟩ = a
          exact hc.2
      have hG0 : G (projS ω) = 0 := by simp [G, hnot]
      rw [hG0]
      simp [hω]
  have hinner_acc : (rt.innerPhaseLaw B hpos hE D K).expect
      (fun ω : rt.Sample U =>
        (if ω ∈ S then (1 : ℝ) else 0) *
          rt.acceptanceProduct B hpos D hDI K h l ω) =
      rt.acceptedMass B hpos hE D hDI K h l S := by
    rw [show (fun ω : rt.Sample U =>
        (if ω ∈ S then (1 : ℝ) else 0) *
          rt.acceptanceProduct B hpos D hDI K h l ω) =
        (fun ω : rt.Sample U =>
          if ω ∈ S then rt.acceptanceProduct B hpos D hDI K h l ω else 0) by
      funext ω
      by_cases hω : ω ∈ S <;> simp [hω]]
    rw [FinProb.expect_indicator]
    rfl
  have hmap := rt.extendedLaw_map_oldData_eq_innerPhaseLaw B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hyD hr1 hr2
  have hmap' : (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn).map proj =
      (rt.innerPhaseLaw B hpos hE D K).map projS := hmap
  calc
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H)
        = (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn).expect (fun s : rt.ExtSample U Uset yI => G (proj s)) := by
          rw [hpoint_ext]
    _ = ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn).map proj).expect G :=
          (FinProb.expect_map (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn) proj G).symm
    _ = ((rt.innerPhaseLaw B hpos hE D K).map projS).expect G := by rw [hmap']
    _ = (rt.innerPhaseLaw B hpos hE D K).expect
          (fun ω : rt.Sample U => G (projS ω)) :=
          FinProb.expect_map (rt.innerPhaseLaw B hpos hE D K) projS G
    _ = (rt.innerPhaseLaw B hpos hE D K).expect
          (fun ω : rt.Sample U =>
            (if ω ∈ S then (1 : ℝ) else 0) *
              rt.acceptanceProduct B hpos D hDI K h l ω) := by
          rw [hpoint_inner]
    _ = rt.acceptedMass B hpos hE D hDI K h l S := hinner_acc

set_option maxHeartbeats 2000000 in
lemma pi_bind_split
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {β : Type*} [Fintype β] [DecidableEq β]
    (p : ∀ i, FinProb (X i))
    (P : ι → Prop) [DecidablePred P]
    (K : (∀ i, X i) → FinProb β) :
    (FinProb.pi p).bind K =
      (FinProb.pi (fun i : {i : ι // P i} => p i.1)).bind
        (fun y =>
          (FinProb.pi (fun i : {i : ι // ¬ P i} => p i.1)).bind
            (fun z => K ((LeafCondition.piSplitPred (X := X) P).symm (y, z)))) := by
  classical
  ext b
  let e := LeafCondition.piSplitPred (X := X) P
  let oldT := ∀ i : {i : ι // P i}, X i.1
  let newT := ∀ i : {i : ι // ¬ P i}, X i.1
  rw [FinProb.bind_apply]
  have hsum : (∑ g : ∀ i, X i, (FinProb.pi p).mass g * (K g).mass b) =
      ∑ yz : oldT × newT,
        (FinProb.pi p).mass (e.symm yz) * (K (e.symm yz)).mass b := by
    refine Fintype.sum_equiv e (fun g : ∀ i, X i =>
      (FinProb.pi p).mass g * (K g).mass b)
      (fun yz : oldT × newT =>
        (FinProb.pi p).mass (e.symm yz) * (K (e.symm yz)).mass b) ?_
    intro g
    rw [Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_prod_type]
  rw [FinProb.bind_apply]
  have hstep : ∀ y : oldT,
      (∑ z : newT, (FinProb.pi p).mass (e.symm (y, z)) *
        (K (e.symm (y, z))).mass b)
      =
      (FinProb.pi (fun i : {i : ι // P i} => p i.1)).mass y *
        ∑ z : newT, (FinProb.pi (fun i : {i : ι // ¬ P i} => p i.1)).mass z *
          (K (e.symm (y, z))).mass b := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [LeafCondition.pi_mass_piSplitPred p P y z]
    ring
  rw [Finset.sum_congr rfl (fun y _ => hstep y)]
  rfl

set_option maxHeartbeats 1500000 in
lemma pi_map_indexEquiv
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (e : ι ≃ κ) (p : ∀ i, FinProb (X i)) :
    (FinProb.pi p).map (fun x k => x (e.symm k)) =
      FinProb.pi (fun k => p (e.symm k)) := by
  classical
  let Φ := Equiv.piCongrLeft' (fun i => X i) e
  have hfun : (fun x : ∀ i, X i => fun k => x (e.symm k)) = Φ := rfl
  rw [hfun]
  apply FinProb.ext_mass
  funext y
  rw [FinProb.map_apply]
  have hmain : (∑ x : ∀ i, X i,
      if Φ x = y then (FinProb.pi p).mass x else 0) =
      (FinProb.pi p).mass (Φ.symm y) := by
    rw [Finset.sum_eq_single (Φ.symm y)]
    · rw [if_pos (Φ.apply_symm_apply y)]
    · intro x _ hx
      have hneq : Φ x ≠ y := by
        intro h
        apply hx
        rw [← h]
        exact (Φ.symm_apply_apply x).symm
      rw [if_neg hneq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hmain, FinProb.pi_apply, FinProb.pi_apply]
  let g : κ → ℝ := fun k =>
    (p (e.symm k)).mass ((Φ.symm y) (e.symm k))
  have h1 : (∏ i, (p i).mass ((Φ.symm y) i)) = ∏ i, g (e i) := by
    apply Fintype.prod_congr
    intro i
    simp only [g]
    rw [Equiv.symm_apply_apply e i]
  have h2 : (∏ i, g (e i)) = ∏ k, g k := Equiv.prod_comp e g
  have h3 : (∏ k, g k) = ∏ k, (p (e.symm k)).mass (y k) := by
    apply Fintype.prod_congr
    intro k
    simp [g, Φ]
  exact h1.trans (h2.trans h3)

lemma piSplitPred_symm_apply_of_pos
    {ι : Type*} {X : ι → Type*}
    (P : ι → Prop) [DecidablePred P]
    (y : ∀ i : {i : ι // P i}, X i.1)
    (z : ∀ i : {i : ι // ¬ P i}, X i.1)
    (i : ι) (h : P i) :
    (LeafCondition.piSplitPred (X := X) P).symm (y, z) i = y ⟨i, h⟩ := by
  simp [LeafCondition.piSplitPred, h]

lemma piSplitPred_symm_apply_of_neg
    {ι : Type*} {X : ι → Type*}
    (P : ι → Prop) [DecidablePred P]
    (y : ∀ i : {i : ι // P i}, X i.1)
    (z : ∀ i : {i : ι // ¬ P i}, X i.1)
    (i : ι) (h : ¬ P i) :
    (LeafCondition.piSplitPred (X := X) P).symm (y, z) i = z ⟨i, h⟩ := by
  simp [LeafCondition.piSplitPred, h]

lemma oldBlockPart_piSplit_symm
    (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    (y : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (z : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U) :
    rt.oldBlockPart D r1 r2
      ((LeafCondition.piSplitPred
        (X := fun b : rt.OtherBlockIndex D r1 r2 =>
          ↥(rt.rootBlockIndex D b.1) → U)
        (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z))
    = fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b) := by
  funext b
  unfold oldBlockPart
  have hP := ((rt.oldBlockSplitEquiv D r1 r2).symm b).2
  have h := piSplitPred_symm_apply_of_pos
    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
      ↥(rt.rootBlockIndex D b.1) → U)
    (fun b => rt.oldBlocksInRootBlockPred D D b.1) y z
    ((rt.oldBlockSplitEquiv D r1 r2).symm b).1 hP
  rw [h]

lemma newPart_piSplit_symm
    (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    (y : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (z : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1}) :
    ((LeafCondition.piSplitPred
      (X := fun b : rt.OtherBlockIndex D r1 r2 =>
        ↥(rt.rootBlockIndex D b.1) → U)
      (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z)) b.1
    = z b := by
  have h := piSplitPred_symm_apply_of_neg
    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
      ↥(rt.rootBlockIndex D b.1) → U)
    (fun b => rt.oldBlocksInRootBlockPred D D b.1) y z b.1 b.2
  rw [h]

noncomputable def newBlockPart (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    (b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1}) →
      ↥(rt.rootBlockIndex D b.1.1) → U :=
  fun b => g b.1

lemma newBlockPart_piSplit_symm
    (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    (y : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (z : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U) :
    rt.newBlockPart D r1 r2
      ((LeafCondition.piSplitPred
        (X := fun b : rt.OtherBlockIndex D r1 r2 =>
          ↥(rt.rootBlockIndex D b.1) → U)
        (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z))
    = z := by
  funext b
  unfold newBlockPart
  exact rt.newPart_piSplit_symm D r1 r2 y z b

set_option maxHeartbeats 1500000 in
lemma oldBlockPi_map_reindex
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D)) :
    (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1} =>
      rt.blockDist B hpos D K x b.1.1)).map
      (fun y b' => y ((rt.oldBlockSplitEquiv D r1 r2).symm b'))
    = FinProb.pi (fun b' : {b' : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b'} =>
      rt.blockDist B hpos D K x b'.1) := by
  classical
  have h := pi_map_indexEquiv (e := rt.oldBlockSplitEquiv D r1 r2)
    (p := fun b : {b : rt.OtherBlockIndex D r1 r2 //
      rt.oldBlocksInRootBlockPred D D b.1} =>
      rt.blockDist B hpos D K x b.1.1)
  refine h.trans ?_
  congr 1

set_option maxHeartbeats 2000000 in
lemma fOf_piSplit_symm
    (B : BipartiteHost U) (hn : 0 < B.n) (D : Finset V) {Uset : Finset V}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (y : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (z : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U) :
    rt.fOf hU r1 r2
      ((LeafCondition.piSplitPred
        (X := fun b : rt.OtherBlockIndex D r1 r2 =>
          ↥(rt.rootBlockIndex D b.1) → U)
        (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z))
    = rt.restrictOldToUset D hU
        (rt.oldBlockAssemble B hn D D
          (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b))) := by
  classical
  unfold fOf
  have hP : rt.oldBlocksInRootBlockPred D D (rt.oldBlockIdx hU r1 r2).1 := by
    change (rt.oldBlockIdx hU r1 r2).1 ∈
      rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D))
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    have hwU : w.1 ∈ rt.Rset Uset := by
      have hwB : w ∈ rt.rootBlock Uset := by
        have hw0 := hw
        change w ∈ rt.rootBlockIndex D
          (Sum.inl (⟨Uset, hU⟩ : ↥(rt.components D))) at hw0
        change w ∈ rt.rootBlock Uset at hw0
        exact hw0
      exact (Finset.mem_filter.mp hwB).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rt.Rset_mono (rt.component_subset_I_sdiff hU) hwU⟩
  have hg := piSplitPred_symm_apply_of_pos
    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
      ↥(rt.rootBlockIndex D b.1) → U)
    (fun b => rt.oldBlocksInRootBlockPred D D b.1) y z
    (rt.oldBlockIdx hU r1 r2) hP
  rw [hg]
  let A : {b : rt.OtherBlockIndex D r1 r2 //
      rt.oldBlocksInRootBlockPred D D b.1} := ⟨rt.oldBlockIdx hU r1 r2, hP⟩
  let B' : {b : rt.OtherBlockIndex D r1 r2 //
      rt.oldBlocksInRootBlockPred D D b.1} :=
    (rt.oldBlockSplitEquiv D r1 r2).symm (rt.componentOldBlock D hU)
  have hy : A = B' := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hL : (rt.rootBlockFunEquiv (U := U) Uset).symm (y A) =
      (rt.rootBlockFunEquiv (U := U) Uset).symm (y B') := by
    cases hy
    rfl
  change (rt.rootBlockFunEquiv (U := U) Uset).symm (y A) =
    rt.restrictOldToUset D hU
      (rt.oldBlockAssemble B hn D D
        (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)))
  rw [hL]
  have h := rt.oldBlockAssemble_restrictRset_Uset B hn D hU
    (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b))
  change (rt.rootBlockFunEquiv (U := U) Uset).symm
    ((fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b))
      (rt.componentOldBlock D hU)) = _
  rw [← h]
  rfl

set_option maxHeartbeats 3000000 in
lemma extendedKernel_map_assemble_triple
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    ((rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map (rt.assemble hU r1 r2 x g)).map
      (fun s : rt.ExtSample U Uset yI =>
        (s.1.1, rt.restrictRset (rt.I \ D) s.1.2, rt.restrictRset D s.1.2))
    = (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map
      (fun rdata => (x, rt.oldBlockAssemble B hn D D (rt.oldBlockPart D r1 r2 g),
        rt.newW D r1 r2 (rt.newBlockPart D r1 r2 g) rdata)) := by
  classical
  rw [FinProb.map_map]
  congr 1
  funext rdata
  have h1 := rt.assemble_restrictRset_old_eq_oldBlockPart B hn hU r1 r2 x g rdata
  have h2 := rt.assemble_restrictRset_D_eq hU r1 r2 x g
    (rt.newBlockPart D r1 r2 g) rdata (by intro b; rfl)
  change ((rt.assemble hU r1 r2 x g rdata).1.1,
    rt.restrictRset (rt.I \ D) (rt.assemble hU r1 r2 x g rdata).1.2,
    rt.restrictRset D (rt.assemble hU r1 r2 x g rdata).1.2) =
    (x, rt.oldBlockAssemble B hn D D (rt.oldBlockPart D r1 r2 g),
      rt.newW D r1 r2 (rt.newBlockPart D r1 r2 g) rdata)
  rw [h1, h2]
  rfl

set_option maxHeartbeats 3000000 in
lemma extendedKernel_piSplit_eq_extraKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (y : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U)
    (z : (b : {b : rt.OtherBlockIndex D r1 r2 //
        ¬ rt.oldBlocksInRootBlockPred D D b.1}) →
        ↥(rt.rootBlockIndex D b.1.1) → U) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
        ((LeafCondition.piSplitPred
          (X := fun b : rt.OtherBlockIndex D r1 r2 =>
            ↥(rt.rootBlockIndex D b.1) → U)
          (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z)) =
      rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn (rt.extendFromJ B hn D (rt.restrictX x D hDI))
        (rt.restrictOldToUset D hU
          (rt.oldBlockAssemble B hn D D
            (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)))) := by
  classical
  let xcan := rt.extendFromJ B hn D (rt.restrictX x D hDI)
  let wOld := rt.oldBlockAssemble B hn D D
    (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b))
  have hxy : ∀ v : ↥rt.I, v.1 ∈ D → x v = xcan v := by
    intro v hv
    change x v = (rt.extendFromJ B hn D (rt.restrictX x D hDI)) v
    unfold extendFromJ restrictX
    simp only [dif_pos hv]
  let g := (LeafCondition.piSplitPred
    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
      ↥(rt.rootBlockIndex D b.1) → U)
    (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z)
  have hx := rt.extendedKernel_eq_of_agree_on_D (B := B) (hpos := hpos)
    (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ)
    (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU) (uI := uI) (yI := yI)
    (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2) (hn := hn)
    (x1 := x) (x2 := xcan) hxy g
  rw [hx]
  have hdef : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn xcan g =
      rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn xcan (rt.fOf hU r1 r2 g) := by
    unfold extendedKernel extendedKernelF
    rfl
  rw [hdef]
  have hf := rt.fOf_piSplit_symm B hn D hU r1 r2 y z
  change rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn xcan
        (rt.fOf hU r1 r2
          ((LeafCondition.piSplitPred
            (X := fun b : rt.OtherBlockIndex D r1 r2 =>
              ↥(rt.rootBlockIndex D b.1) → U)
            (fun b => rt.oldBlocksInRootBlockPred D D b.1)).symm (y, z))) =
    rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn xcan (rt.restrictOldToUset D hU wOld)
  rw [hf]

set_option maxHeartbeats 1500000 in
lemma extraKernel_map_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) (wOld : ↥(rt.Rset (rt.I \ D)) → U) :
    (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn (rt.restrictX x D hDI) wOld).map
      (fun wD => (x, wOld, wD)) =
      (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 //
          ¬ rt.oldBlocksInRootBlockPred D D b.1} =>
        rt.blockDist B hpos D K
          (rt.extendFromJ B hn D (rt.restrictX x D hDI)) b.1.1)).bind
        (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 //
            ¬ rt.oldBlocksInRootBlockPred D D b.1}) →
            ↥(rt.rootBlockIndex D b.1.1) → U =>
          (rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn (rt.extendFromJ B hn D (rt.restrictX x D hDI))
            (rt.restrictOldToUset D hU wOld)).map
            (fun rdata => (x, wOld, rt.newW D r1 r2 z rdata))) := by
  classical
  unfold extraKernel
  dsimp only
  rw [FinProb.map_bind]
  congr 1
  funext z
  rw [FinProb.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma newPi_extendedKernel_eq_extraKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (y : ∀ b : {b : rt.OtherBlockIndex D r1 r2 //
        rt.oldBlocksInRootBlockPred D D b.1},
        ↥(rt.rootBlockIndex D b.1.1) → U) :
    let P : rt.OtherBlockIndex D r1 r2 → Prop :=
      fun b => rt.oldBlocksInRootBlockPred D D b.1
    let e := LeafCondition.piSplitPred
      (X := fun b : rt.OtherBlockIndex D r1 r2 =>
        ↥(rt.rootBlockIndex D b.1) → U) P
    let xcan := rt.extendFromJ B hn D (rt.restrictX x D hDI)
    (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
        rt.blockDist B hpos D K xcan b.1.1)).bind
      (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b}) →
          ↥(rt.rootBlockIndex D b.1.1) → U =>
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x (e.symm (y, z))).map
          (fun rdata =>
            (x, rt.oldBlockAssemble B hn D D
              (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)),
              rt.newW D r1 r2 z rdata)))
    = (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn (rt.restrictX x D hDI)
        (rt.oldBlockAssemble B hn D D
          (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)))).map
        (fun wD =>
          (x, rt.oldBlockAssemble B hn D D
            (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)), wD)) := by
  classical
  intro P e
  let xcan := rt.extendFromJ B hn D (rt.restrictX x D hDI)
  let wOld := rt.oldBlockAssemble B hn D D
    (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b))
  let f := rt.restrictOldToUset D hU wOld
  have hK : (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
        rt.blockDist B hpos D K xcan b.1.1)).bind
      (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b}) →
          ↥(rt.rootBlockIndex D b.1.1) → U =>
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x (e.symm (y, z))).map
          (fun rdata => (x, wOld, rt.newW D r1 r2 z rdata))) =
      (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
        rt.blockDist B hpos D K xcan b.1.1)).bind
        (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b}) →
            ↥(rt.rootBlockIndex D b.1.1) → U =>
          (rt.extendedKernelF B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn xcan f).map
            (fun rdata => (x, wOld, rt.newW D r1 r2 z rdata))) := by
    refine FinProb.bind_congr
      (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
        rt.blockDist B hpos D K xcan b.1.1)) _ _ ?_
    intro z
    rw [extendedKernel_piSplit_eq_extraKernel (B := B) (hpos := hpos)
      (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ)
      (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU) (uI := uI)
      (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
      (hn := hn) (x := x) (y := y) (z := z)]
  have hR := extraKernel_map_eq (B := B) (hpos := hpos) (hE := hE)
    (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ) (τ := τ) (c0 := c0)
    (hphase := hphase) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
    (hyB := hyB) (r1 := r1) (r2 := r2) (hn := hn) (x := x) (wOld := wOld)
  exact hK.trans hR.symm

set_option maxHeartbeats 8000000 in
lemma extendedKernelLaw_map_triple_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) :
    ((rt.otherBlockLaw B hpos D K x r1 r2).bind
        (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map (rt.assemble hU r1 r2 x g))).map
      (fun s : rt.ExtSample U Uset yI =>
        (s.1.1, rt.restrictRset (rt.I \ D) s.1.2, rt.restrictRset D s.1.2))
    = (FinProb.pi (fun b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b} =>
      rt.blockDist B hpos D K x b.1)).bind
      (fun y => (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn (rt.restrictX x D hDI)
        (rt.oldBlockAssemble B hn D D y)).map
        (fun wD => (x, rt.oldBlockAssemble B hn D D y, wD))) := by
  classical
  unfold otherBlockLaw
  rw [FinProb.map_bind]
  let P : rt.OtherBlockIndex D r1 r2 → Prop :=
    fun b => rt.oldBlocksInRootBlockPred D D b.1
  have hK : ∀ g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U,
      ((rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map (rt.assemble hU r1 r2 x g)).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.restrictRset (rt.I \ D) s.1.2, rt.restrictRset D s.1.2))
      = (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
        (fun rdata => (x, rt.oldBlockAssemble B hn D D (rt.oldBlockPart D r1 r2 g),
          rt.newW D r1 r2 (rt.newBlockPart D r1 r2 g) rdata)) := by
    intro g
    exact rt.extendedKernel_map_assemble_triple (B := B) (hpos := hpos)
      (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ)
      (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU) (uI := uI)
      (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
      (hn := hn) (x := x) (g := g)
  rw [FinProb.bind_congr
    (FinProb.pi (fun b : rt.OtherBlockIndex D r1 r2 =>
      rt.blockDist B hpos D K x b.1)) _ _ hK]
  rw [pi_bind_split
    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
      ↥(rt.rootBlockIndex D b.1) → U)
    (fun b => rt.blockDist B hpos D K x b.1) P
    (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).map
      (fun rdata => (x, rt.oldBlockAssemble B hn D D (rt.oldBlockPart D r1 r2 g),
        rt.newW D r1 r2 (rt.newBlockPart D r1 r2 g) rdata)))]
  let xcan := rt.extendFromJ B hn D (rt.restrictX x D hDI)
  have hxy : ∀ v : ↥rt.I, v.1 ∈ D → x v = xcan v := by
    intro v hv
    change x v = (rt.extendFromJ B hn D (rt.restrictX x D hDI)) v
    unfold extendFromJ restrictX
    simp only [dif_pos hv]
  have hpi := rt.newBlockPi_eq_of_agree_on_D B hpos D K hxy r1 r2
  have hInner : ∀ y : (b : {b : rt.OtherBlockIndex D r1 r2 // P b}) →
      ↥(rt.rootBlockIndex D b.1.1) → U,
      (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
          rt.blockDist B hpos D K x b.1.1)).bind
        (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b}) →
            ↥(rt.rootBlockIndex D b.1.1) → U =>
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn x
            ((LeafCondition.piSplitPred
              (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))).map
            (fun rdata =>
              (x, rt.oldBlockAssemble B hn D D
                (rt.oldBlockPart D r1 r2
                  ((LeafCondition.piSplitPred
                    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                      ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))),
                rt.newW D r1 r2
                  (rt.newBlockPart D r1 r2
                    ((LeafCondition.piSplitPred
                      (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                        ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))) rdata)))
      = (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn (rt.restrictX x D hDI)
          (rt.oldBlockAssemble B hn D D
            (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)))).map
          (fun wD =>
            (x, rt.oldBlockAssemble B hn D D
              (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)), wD)) := by
    intro y
    have hA : (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
          rt.blockDist B hpos D K x b.1.1)).bind
        (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b}) →
            ↥(rt.rootBlockIndex D b.1.1) → U =>
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn x
            ((LeafCondition.piSplitPred
              (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))).map
            (fun rdata =>
              (x, rt.oldBlockAssemble B hn D D
                (rt.oldBlockPart D r1 r2
                  ((LeafCondition.piSplitPred
                    (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                      ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))),
                rt.newW D r1 r2
                  (rt.newBlockPart D r1 r2
                    ((LeafCondition.piSplitPred
                      (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                        ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))) rdata)))
      = (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
          rt.blockDist B hpos D K x b.1.1)).bind
        (fun z : (b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b}) →
            ↥(rt.rootBlockIndex D b.1.1) → U =>
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn x
            ((LeafCondition.piSplitPred
              (X := fun b : rt.OtherBlockIndex D r1 r2 =>
                ↥(rt.rootBlockIndex D b.1) → U) P).symm (y, z))).map
            (fun rdata =>
              (x, rt.oldBlockAssemble B hn D D
                (fun b => y ((rt.oldBlockSplitEquiv D r1 r2).symm b)),
                rt.newW D r1 r2 z rdata))) := by
      refine FinProb.bind_congr
        (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // ¬ P b} =>
          rt.blockDist B hpos D K x b.1.1)) _ _ ?_
      intro z
      have ho := rt.oldBlockPart_piSplit_symm D r1 r2 y z
      have hn := rt.newBlockPart_piSplit_symm D r1 r2 y z
      rw [ho, hn]
    rw [hA, hpi]
    exact newPi_extendedKernel_eq_extraKernel (B := B) (hpos := hpos)
      (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ)
      (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU) (uI := uI)
      (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
      (hn := hn) (x := x) (y := y)
  rw [FinProb.bind_congr
    (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
      rt.blockDist B hpos D K x b.1.1)) _ _ hInner]
  let r : (∀ b : {b : rt.OtherBlockIndex D r1 r2 // P b},
      ↥(rt.rootBlockIndex D b.1.1) → U) →
      (∀ b' : {b' : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b'}, ↥(rt.rootBlockIndex D b'.1) → U) :=
    fun y b' => y ((rt.oldBlockSplitEquiv D r1 r2).symm b')
  let F : (∀ b' : {b' : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D b'}, ↥(rt.rootBlockIndex D b'.1) → U) →
      FinProb ((↥rt.I → U) × ((↥(rt.Rset (rt.I \ D)) → U) ×
        (↥(rt.Rset D) → U))) :=
    fun yB => (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn (rt.restrictX x D hDI)
      (rt.oldBlockAssemble B hn D D yB)).map
      (fun wD => (x, rt.oldBlockAssemble B hn D D yB, wD))
  change (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
      rt.blockDist B hpos D K x b.1.1)).bind (fun y => F (r y))
    = (FinProb.pi (fun b' : {b' : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b'} =>
      rt.blockDist B hpos D K x b'.1)).bind F
  rw [← FinProb.bind_map_left
    (p := FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
      rt.blockDist B hpos D K x b.1.1))
    (f := r) (K := F)]
  have hmap : (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
      rt.blockDist B hpos D K x b.1.1)).map r =
      (FinProb.pi (fun b' : {b' : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b'} =>
      rt.blockDist B hpos D K x b'.1)) :=
    rt.oldBlockPi_map_reindex B hpos D K x r1 r2
  rw [hmap]

set_option maxHeartbeats 4000000 in
lemma extendedLaw_map_triple_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn).map
      (fun s : rt.ExtSample U Uset yI =>
        (s.1.1, rt.restrictRset (rt.I \ D) s.1.2, rt.restrictRset D s.1.2))
    = (rt.innerLaw B hpos hE).bind (fun x : ↥rt.I → U =>
      (FinProb.pi (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInRootBlockPred D D b} =>
        rt.blockDist B hpos D K x b.1)).bind
        (fun y => (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn (rt.restrictX x D hDI)
          (rt.oldBlockAssemble B hn D D y)).map
          (fun wD => (x, rt.oldBlockAssemble B hn D D y, wD)))) := by
  classical
  unfold extendedLaw
  rw [FinProb.map_bind]
  refine FinProb.bind_congr (rt.innerLaw B hpos hE) _ _ ?_
  intro x
  exact rt.extendedKernelLaw_map_triple_eq (B := B) (hpos := hpos)
    (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ)
    (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU) (uI := uI)
    (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
    (hn := hn) (x := x)

set_option maxHeartbeats 1500000 in
lemma expect_bind
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : FinProb α) (K : α → FinProb β) (f : β → ℝ) :
    (p.bind K).expect f = p.expect (fun a => (K a).expect f) := by
  classical
  unfold FinProb.expect
  simp only [FinProb.bind_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

set_option maxHeartbeats 2000000 in
lemma innerPhaseLaw_expect_oldData
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (hn : 0 < B.n)
    (F : (↥rt.I → U) → (↥(rt.Rset (rt.I \ D)) → U) → ℝ) :
    (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U => F ω.1 (rt.restrictRset (rt.I \ D) ω.2))
    = (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect
          (fun y : (b : {b : rt.BlockIndex D //
              rt.oldBlocksInRootBlockPred D D b}) →
              ↥(rt.rootBlockIndex D b.1) → U =>
            F x (rt.oldBlockAssemble B hn D D y))) := by
  classical
  rw [← FinProb.expect_map (rt.innerPhaseLaw B hpos hE D K)
    (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D) ω.2))
    (fun p : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) => F p.1 p.2)]
  rw [rt.innerPhaseLaw_map_oldData_eq B hpos hE D K hn]
  rw [expect_bind]
  congr 1
  funext x
  rw [FinProb.expect_map]

set_option maxHeartbeats 4000000 in
lemma acceptedMass_phaseFiber_atom_eq_innerLaw_oldPi
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (v : ↥rt.I) (a : U) :
    rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l ∩ Finset.univ.filter
        (fun ω : rt.Sample U => ω.1 v = a))
    = (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect
          (fun y : (b : {b : rt.BlockIndex D //
              rt.oldBlocksInRootBlockPred D D b}) →
              ↥(rt.rootBlockIndex D b.1) → U =>
            if (rt.restrictX x D hDI, rt.oldBlockAssemble B hn D D y)
                = (fun v : ↥D => l (Sum.inl v),
                   fun r : ↥(rt.Rset (rt.I \ D)) => l (Sum.inr r))
            then (if x v = a then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)
            else 0)) := by
  classical
  let lD : ↥D → U := fun v => l (Sum.inl v)
  let lW : ↥(rt.Rset (rt.I \ D)) → U := fun r => l (Sum.inr r)
  let G : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) → ℝ := fun p =>
    if (rt.restrictX p.1 D hDI, p.2) = (lD, lW) then
      (if p.1 v = a then
        rt.acceptanceProductOfInner B hpos D hDI K h l p.1 else 0)
    else 0
  let S : Finset (rt.Sample U) :=
    rt.phaseFiber D hDI l ∩ Finset.univ.filter
      (fun ω : rt.Sample U => ω.1 v = a)
  have hacc : rt.acceptedMass B hpos hE D hDI K h l S =
      (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U =>
          if ω ∈ S then rt.acceptanceProduct B hpos D hDI K h l ω else 0) := by
    exact (FinProb.expect_indicator (rt.innerPhaseLaw B hpos hE D K) S
      (fun ω => rt.acceptanceProduct B hpos D hDI K h l ω)).symm
  have hfun : (fun ω : rt.Sample U =>
      if ω ∈ S then rt.acceptanceProduct B hpos D hDI K h l ω else 0)
      = (fun ω : rt.Sample U =>
        G (ω.1, rt.restrictRset (rt.I \ D) ω.2)) := by
    funext ω
    have hmem : ω ∈ S ↔
        rt.phaseCoords D hDI ω = l ∧ ω.1 v = a := by
      simp [S, rt.mem_phaseFiber]
    let p : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D)) → U) :=
      (ω.1, rt.restrictRset (rt.I \ D) ω.2)
    have hp_phase : (rt.restrictX p.1 D hDI, p.2) = (lD, lW) →
        rt.phaseCoords D hDI ω = l := by
      intro hp
      have hp1 : rt.restrictX p.1 D hDI = lD := congrArg Prod.fst hp
      have hp2 : p.2 = lW := congrArg Prod.snd hp
      funext z
      cases z with
      | inl d => exact congrFun hp1 d
      | inr r => exact congrFun hp2 r
    by_cases hp : (rt.restrictX p.1 D hDI, p.2) = (lD, lW)
    · have hlc := hp_phase hp
      have hp1 : rt.restrictX p.1 D hDI = lD := congrArg Prod.fst hp
      have hp2 : p.2 = lW := congrArg Prod.snd hp
      by_cases hva : ω.1 v = a
      · have hpv : p.1 v = a := hva
        have hωS : ω ∈ S := hmem.mpr ⟨hlc, hva⟩
        change (if ω ∈ S then _ else 0) = G p
        rw [if_pos hωS]
        dsimp only [G]
        rw [if_pos hp, if_pos hpv]
        rw [rt.acceptanceProduct_eq_ofInner]
      · have hpv : ¬ p.1 v = a := hva
        have hωS : ω ∉ S := by
          intro h
          exact hva (hmem.mp h).2
        change (if ω ∈ S then _ else 0) = G p
        rw [if_neg hωS]
        dsimp only [G]
        rw [if_pos hp, if_neg hpv]
    · have hωS : ω ∉ S := by
        intro h
        have hc := (hmem.mp h).1
        apply hp
        apply Prod.ext
        · funext d
          exact congrFun hc (Sum.inl d)
        · funext r
          exact congrFun hc (Sum.inr r)
      change (if ω ∈ S then _ else 0) = G p
      rw [if_neg hωS]
      dsimp only [G]
      rw [if_neg hp]
  rw [show rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l ∩ Finset.univ.filter
        (fun ω : rt.Sample U => ω.1 v = a)) =
        rt.acceptedMass B hpos hE D hDI K h l S from rfl]
  rw [hacc, hfun]
  rw [rt.innerPhaseLaw_expect_oldData B hpos hE D K hn
    (fun x wOld => G (x, wOld))]

lemma localW_eq_of_phaseCoords_eq
    (D : Finset V) (hDI : D ⊆ rt.I) {ω1 ω2 : rt.Sample U}
    (hl : rt.phaseCoords D hDI ω1 = rt.phaseCoords D hDI ω2)
    (J : Finset V) (hJ : J ∈ rt.components D) :
    rt.localW J ω1 = rt.localW J ω2 := by
  funext r
  have hr : r.1 ∈ rt.Rset (rt.I \ D) :=
    rt.Rset_mono (rt.component_subset_I_sdiff hJ) r.2
  have hval := congrFun hl (Sum.inr ⟨r.1, hr⟩)
  have hval' : ω1.2 ⟨r.1, rt.Rset_subset_R (rt.I \ D) hr⟩ =
      ω2.2 ⟨r.1, rt.Rset_subset_R (rt.I \ D) hr⟩ := by
    dsimp only [phaseCoords] at hval
    exact hval
  have hroot : (⟨r.1, rt.Rset_subset_R J r.2⟩ : ↥rt.R) =
      ⟨r.1, rt.Rset_subset_R (rt.I \ D) hr⟩ := by
    apply Subtype.ext
    rfl
  unfold localW restrictW
  rw [hroot]
  exact hval'

lemma localB_eq_of_phaseCoords_eq
    (D : Finset V) (hDI : D ⊆ rt.I) {ω1 ω2 : rt.Sample U}
    (hl : rt.phaseCoords D hDI ω1 = rt.phaseCoords D hDI ω2)
    (J : Finset V) (hJ : J ∈ rt.components D) :
    rt.localB J ω1 = rt.localB J ω2 := by
  funext b
  have hbD : b.1 ∈ D := rt.component_Bset_subset_D hJ b.2
  have hval := congrFun hl (Sum.inl ⟨b.1, hbD⟩)
  have hval' : ω1.1 ⟨b.1, hDI hbD⟩ = ω2.1 ⟨b.1, hDI hbD⟩ := by
    dsimp only [phaseCoords] at hval
    exact hval
  have hroot : (⟨b.1, rt.Bset_subset_I J b.2⟩ : ↥rt.I) =
      ⟨b.1, hDI hbD⟩ := by
    apply Subtype.ext
    rfl
  unfold localB restrictB
  rw [hroot]
  exact hval'

lemma phaseEventPred_of_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ) {ω1 ω2 : rt.Sample U}
    (hl : rt.phaseCoords D hDI ω1 = rt.phaseCoords D hDI ω2) :
    rt.phaseEventPred B hpos hE D hDI K h τ ω1 ↔
      rt.phaseEventPred B hpos hE D hDI K h τ ω2 := by
  unfold phaseEventPred
  constructor
  · intro hh
    refine ⟨?_, ?_⟩
    · intro a b hab
      apply hh.1
      rw [← hl] at hab
      exact hab
    · intro J hJ
      have hW := rt.localW_eq_of_phaseCoords_eq D hDI hl J hJ
      have hB := rt.localB_eq_of_phaseCoords_eq D hDI hl J hJ
      simpa [hW, hB] using hh.2 J hJ
  · intro hh
    refine ⟨?_, ?_⟩
    · intro a b hab
      apply hh.1
      rw [hl] at hab
      exact hab
    · intro J hJ
      have hW := rt.localW_eq_of_phaseCoords_eq D hDI hl J hJ
      have hB := rt.localB_eq_of_phaseCoords_eq D hDI hl J hJ
      simpa [hW, hB] using hh.2 J hJ

lemma mem_phaseEvent_of_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ) {ω1 ω2 : rt.Sample U}
    (hl : rt.phaseCoords D hDI ω1 = rt.phaseCoords D hDI ω2) :
    ω1 ∈ rt.phaseEvent B hpos hE D hDI K h τ ↔
      ω2 ∈ rt.phaseEvent B hpos hE D hDI K h τ := by
  simp only [phaseEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact rt.phaseEventPred_of_phaseCoords_eq B hpos hE D hDI K h τ hl

lemma mem_phaseEvent_iff_phaseCoords_mem_image
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ) (ω : rt.Sample U) :
    ω ∈ rt.phaseEvent B hpos hE D hDI K h τ ↔
      rt.phaseCoords D hDI ω ∈
        (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI) := by
  constructor
  · intro hω
    exact Finset.mem_image.mpr ⟨ω, hω, rfl⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨ω0, hω0, hl⟩
    have heq := rt.mem_phaseEvent_of_phaseCoords_eq B hpos hE D hDI K h τ
      (ω1 := ω0) (ω2 := ω) hl
    exact heq.mp hω0

lemma phaseCoords_combineW
    (D : Finset V) (hDI : D ⊆ rt.I) (x : ↥rt.I → U)
    (wOld : ↥(rt.Rset (rt.I \ D)) → U) (wD : ↥(rt.Rset D) → U) :
    rt.phaseCoords D hDI (x, rt.combineW D wD wOld) =
      Sum.elim (rt.restrictX x D hDI) wOld := by
  funext z
  cases z with
  | inl d => rfl
  | inr r =>
      change rt.restrictRset (rt.I \ D) (rt.combineW D wD wOld) r = wOld r
      rw [rt.restrictRset_ID_combineW]

lemma mem_phaseEvent_combineW_iff
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ)
    (x : ↥rt.I → U) (wOld : ↥(rt.Rset (rt.I \ D)) → U)
    (wD : ↥(rt.Rset D) → U) :
    (x, rt.combineW D wD wOld) ∈
        rt.phaseEvent B hpos hE D hDI K h τ ↔
      Sum.elim (rt.restrictX x D hDI) wOld ∈
        (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI) := by
  rw [rt.mem_phaseEvent_iff_phaseCoords_mem_image B hpos hE D hDI K h τ]
  rw [rt.phaseCoords_combineW D hDI x wOld wD]

set_option maxHeartbeats 2000000 in
lemma phaseEvent_acceptanceProduct_combineW
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (v : ↥rt.I) (q : (↥rt.R → U) → U)
    (x : ↥rt.I → U) (wOld : ↥(rt.Rset (rt.I \ D)) → U)
    (wD : ↥(rt.Rset D) → U) :
    (if (x, rt.combineW D wD wOld) ∈
          rt.phaseEvent B hpos hE D hDI K h τ then
        rt.acceptanceProduct B hpos D hDI K h
          (rt.phaseCoords D hDI (x, rt.combineW D wD wOld))
          (x, rt.combineW D wD wOld) *
        (if x v = q (rt.combineW D wD wOld) then 1 else 0) else 0)
    =
    let l := Sum.elim (rt.restrictX x D hDI) wOld
    if l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
        (rt.phaseCoords D hDI)
    then rt.acceptanceProductOfInner B hpos D hDI K h l x *
      (if x v = q (rt.combineW D wD wOld) then 1 else 0) else 0 := by
  classical
  let l := Sum.elim (rt.restrictX x D hDI) wOld
  have hmem := rt.mem_phaseEvent_combineW_iff B hpos hE D hDI K h τ x wOld wD
  by_cases hl : l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
      (rt.phaseCoords D hDI)
  · have hmem' : (x, rt.combineW D wD wOld) ∈
        rt.phaseEvent B hpos hE D hDI K h τ := hmem.mpr hl
    rw [if_pos hmem', if_pos hl]
    rw [rt.phaseCoords_combineW D hDI x wOld wD]
    rw [rt.acceptanceProduct_eq_ofInner]
  · have hmem' : (x, rt.combineW D wD wOld) ∉
        rt.phaseEvent B hpos hE D hDI K h τ := by
      rwa [hmem]
    rw [if_neg hmem', if_neg hl]

set_option maxHeartbeats 4000000 in
lemma acceptedAtomMass_phaseEvent_eq_expect
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (v : ↥rt.I) (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q
    = ((rt.innerLaw B hpos hE).bind (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).bind (fun y =>
            (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn (rt.restrictX x D hDI)
              (rt.oldBlockAssemble B hn D D y)).map
              (fun wD => (x, rt.oldBlockAssemble B hn D D y, wD))))).expect
      (fun t : (↥rt.I → U) ×
          ((↥(rt.Rset (rt.I \ D)) → U) × (↥(rt.Rset D) → U)) =>
        let l := Sum.elim (rt.restrictX t.1 D hDI) t.2.1
        if l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
            (rt.phaseCoords D hDI)
        then (if t.1 v = q (rt.combineW D t.2.2 t.2.1) then
          rt.acceptanceProductOfInner B hpos D hDI K h l t.1 else 0)
        else 0) := by
  classical
  let H : Finset (rt.ExtSample U Uset yI) :=
    Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)
  let P : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI)
  let F : rt.Sample U → ℝ := fun ω =>
    if ω ∈ rt.phaseEvent B hpos hE D hDI K h τ then
      rt.acceptanceProduct B hpos D hDI K h
        (rt.phaseCoords D hDI ω) ω *
      (if ω.1 v = q ω.2 then 1 else 0) else 0
  let G : (↥rt.I → U) ×
      ((↥(rt.Rset (rt.I \ D)) → U) × (↥(rt.Rset D) → U)) → ℝ := fun t =>
    let l := Sum.elim (rt.restrictX t.1 D hDI) t.2.1
    if l ∈ P then
      (if t.1 v = q (rt.combineW D t.2.2 t.2.1) then
        rt.acceptanceProductOfInner B hpos D hDI K h l t.1 else 0)
    else 0
  have hF : rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn H v q =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn).expect (fun s => F s.1) := by
    unfold acceptedAtomMass acceptedWeight
    congr 1
    funext s
    have hxv : (s.1 ∈ LeafCondition.xvEvent rt v q) ↔ s.1.1 v = q s.1.2 := by
      unfold LeafCondition.xvEvent
      simp
    by_cases h1 : s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ
    · have hH : s ∈ H := by simp [H, h1]
      simp [F, H, h1, hH, hxv]
    · have hH : s ∉ H := by simp [H, h1]
      simp [F, H, h1, hH, hxv]
  have htriple : (fun s : rt.ExtSample U Uset yI =>
      (s.1.1, rt.restrictRset (rt.I \ D) s.1.2, rt.restrictRset D s.1.2))
      = (fun s : rt.ExtSample U Uset yI =>
        (s.1.1, (rt.restrictRset (rt.I \ D) s.1.2,
          rt.restrictRset D s.1.2))) := rfl
  have hG : (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).expect (fun s => F s.1) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn).expect (fun s =>
          G (s.1.1, rt.restrictRset (rt.I \ D) s.1.2,
            rt.restrictRset D s.1.2)) := by
    apply congrArg (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).expect
    funext s
    have hpc : Sum.elim (rt.restrictX s.1.1 D hDI)
        (rt.restrictRset (rt.I \ D) s.1.2) =
        rt.phaseCoords D hDI s.1 := by
      funext z
      cases z with
      | inl d => rfl
      | inr r => rfl
    have hc : rt.combineW D (rt.restrictRset D s.1.2)
        (rt.restrictRset (rt.I \ D) s.1.2) = s.1.2 :=
      rt.combineW_restrictRset D s.1.2
    have hmem : rt.phaseCoords D hDI s.1 ∈ P ↔
        s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ := by
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨ω0, hω0, hl⟩
        exact (rt.mem_phaseEvent_of_phaseCoords_eq B hpos hE D hDI K h τ
          (ω1 := ω0) (ω2 := s.1) hl).mp hω0
      · intro h1
        exact Finset.mem_image.mpr ⟨s.1, h1, rfl⟩
    by_cases h1 : s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ
    · have hP : rt.phaseCoords D hDI s.1 ∈ P := hmem.mpr h1
      simp only [F, G, h1, hP, hpc, hc, if_true]
      rw [rt.acceptanceProduct_eq_ofInner]
      by_cases hq : s.1.1 v = q s.1.2 <;> simp [hq]
    · have hP : rt.phaseCoords D hDI s.1 ∉ P := by
        intro hm
        exact h1 (hmem.mp hm)
      simp [F, G, h1, hP, hpc, hc]
  have hMap : (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).expect (fun s =>
        G (s.1.1, rt.restrictRset (rt.I \ D) s.1.2,
          rt.restrictRset D s.1.2)) =
      ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn).map (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.restrictRset (rt.I \ D) s.1.2,
            rt.restrictRset D s.1.2))).expect G := by
    rw [FinProb.expect_map]
  rw [show rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn
      ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
        (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q =
      rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn H v q from rfl]
  rw [hF, hG, hMap]
  rw [rt.extendedLaw_map_triple_eq B hpos hE D hDI K h δ τ c0 hphase
    (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB)
    (r1 := r1) (r2 := r2) (hn := hn)]

lemma sumElim_restrictX_restrictRset_eq_phaseCoords
    (D : Finset V) (hDI : D ⊆ rt.I) (ω : rt.Sample U) :
    Sum.elim (rt.restrictX ω.1 D hDI) (rt.restrictRset (rt.I \ D) ω.2) =
      rt.phaseCoords D hDI ω := by
  funext z
  cases z with
  | inl d => rfl
  | inr r => rfl

lemma expect_indicator_const
    {α : Type*} [Fintype α] [DecidableEq α] (p : FinProb α)
    (s : Finset α) (c : ℝ) :
    p.expect (fun a => if a ∈ s then c else 0) = c * p.prob s := by
  classical
  rw [FinProb.expect_indicator]
  unfold FinProb.prob
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma innerLaw_oldPi_expect_eq_innerPhaseLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J) (hn : 0 < B.n)
    (Φ : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) → (↥rt.I → U) → ℝ) :
    (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect
          (fun y : (b : {b : rt.BlockIndex D //
              rt.oldBlocksInRootBlockPred D D b}) →
              ↥(rt.rootBlockIndex D b.1) → U =>
            Φ (Sum.elim (rt.restrictX x D hDI)
              (rt.oldBlockAssemble B hn D D y)) x))
    = (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U =>
          Φ (rt.phaseCoords D hDI ω) ω.1) := by
  classical
  have h := rt.innerPhaseLaw_expect_oldData B hpos hE D K hn
    (fun x wOld => Φ (Sum.elim (rt.restrictX x D hDI) wOld) x)
  rw [← h]
  congr 1
  funext ω
  rw [rt.sumElim_restrictX_restrictRset_eq_phaseCoords D hDI ω]

set_option maxHeartbeats 8000000 in
lemma acceptedAtomMass_phaseEvent_eq_innerPhaseLaw_expect
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (v : ↥rt.I) (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q
    = (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U =>
          let l := rt.phaseCoords D hDI ω
          if l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
              (rt.phaseCoords D hDI)
          then rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 *
            (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn (rt.restrictX ω.1 D hDI)
              (rt.restrictRset (rt.I \ D) ω.2)).prob
              (Finset.univ.filter (fun wD : ↥(rt.Rset D) → U =>
                ω.1 v = q (rt.combineW D wD
                  (rt.restrictRset (rt.I \ D) ω.2))))
          else 0) := by
  classical
  let P : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI)
  let Φ : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) → (↥rt.I → U) → ℝ :=
    fun l x =>
      if l ∈ P then
        rt.acceptanceProductOfInner B hpos D hDI K h l x *
          (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn (rt.restrictX x D hDI)
            (fun r => l (Sum.inr r))).prob
            (Finset.univ.filter (fun wD : ↥(rt.Rset D) → U =>
              x v = q (rt.combineW D wD (fun r => l (Sum.inr r)))))
      else 0
  let Q := (rt.innerLaw B hpos hE).bind (fun x : ↥rt.I → U =>
    (FinProb.pi (fun b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D b} =>
      rt.blockDist B hpos D K x b.1)).bind (fun y =>
        (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn (rt.restrictX x D hDI)
          (rt.oldBlockAssemble B hn D D y)).map
          (fun wD => (x, rt.oldBlockAssemble B hn D D y, wD))))
  let G : (↥rt.I → U) ×
      ((↥(rt.Rset (rt.I \ D)) → U) × (↥(rt.Rset D) → U)) → ℝ :=
    fun t =>
      let l := Sum.elim (rt.restrictX t.1 D hDI) t.2.1
      if l ∈ P then
        (if t.1 v = q (rt.combineW D t.2.2 t.2.1) then
          rt.acceptanceProductOfInner B hpos D hDI K h l t.1 else 0)
      else 0
  have step1 := rt.acceptedAtomMass_phaseEvent_eq_expect (B := B)
    (hpos := hpos) (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h)
    (δ := δ) (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU)
    (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
    (hn := hn) (v := v) (q := q)
  have h2 : ∀ (x : ↥rt.I → U)
      (y : (b : {b : rt.BlockIndex D //
          rt.oldBlocksInRootBlockPred D D b}) →
          ↥(rt.rootBlockIndex D b.1) → U),
      (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn (rt.restrictX x D hDI)
        (rt.oldBlockAssemble B hn D D y)).expect
        (fun wD => G (x, rt.oldBlockAssemble B hn D D y, wD))
      = Φ (Sum.elim (rt.restrictX x D hDI)
          (rt.oldBlockAssemble B hn D D y)) x := by
    intro x y
    let l := Sum.elim (rt.restrictX x D hDI)
      (rt.oldBlockAssemble B hn D D y)
    let s : Finset (↥(rt.Rset D) → U) :=
      Finset.univ.filter (fun wD : ↥(rt.Rset D) → U =>
        x v = q (rt.combineW D wD (rt.oldBlockAssemble B hn D D y)))
    have hG : ∀ wD, G (x, rt.oldBlockAssemble B hn D D y, wD) =
        if l ∈ P then
          (if x v = q (rt.combineW D wD (rt.oldBlockAssemble B hn D D y))
          then rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)
        else 0 := by
      intro wD
      rfl
    have hfun : (fun wD => G (x, rt.oldBlockAssemble B hn D D y, wD)) =
        (fun wD => if l ∈ P then
          (if wD ∈ s then rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)
          else 0) := by
      funext wD
      rw [hG wD]
      by_cases hl : l ∈ P <;> simp [hl, s]
    rw [hfun]
    by_cases hl : l ∈ P
    · have hfun2 : (fun wD => if l ∈ P then
          (if wD ∈ s then rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)
          else 0) =
          (fun wD => if wD ∈ s then
            rt.acceptanceProductOfInner B hpos D hDI K h l x else 0) := by
        funext wD
        simp [hl]
      rw [hfun2, expect_indicator_const]
      dsimp only [Φ, l, s]
      rw [if_pos hl]
      rfl
    · have hfun2 : (fun wD => if l ∈ P then
          (if wD ∈ s then rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)
          else 0) = (fun _ : ↥(rt.Rset D) → U => (0 : ℝ)) := by
        funext wD
        simp [hl]
      rw [hfun2]
      dsimp only [Φ, l]
      rw [if_neg hl]
      simp
  have hQexp : Q.expect G =
      (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect (fun y =>
            (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn (rt.restrictX x D hDI)
              (rt.oldBlockAssemble B hn D D y)).expect
              (fun wD => G (x, rt.oldBlockAssemble B hn D D y, wD)))) := by
    dsimp only [Q]
    rw [expect_bind]
    congr 1
    funext x
    rw [expect_bind]
    congr 1
    funext y
    rw [FinProb.expect_map]
  have hQexp2 : (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect (fun y =>
            (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn (rt.restrictX x D hDI)
              (rt.oldBlockAssemble B hn D D y)).expect
              (fun wD => G (x, rt.oldBlockAssemble B hn D D y, wD)))) =
      (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect (fun y =>
            Φ (Sum.elim (rt.restrictX x D hDI)
              (rt.oldBlockAssemble B hn D D y)) x)) := by
    congr 1
    funext x
    congr 1
    funext y
    exact h2 x y
  calc
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q
        = Q.expect G := step1
    _ = (rt.innerLaw B hpos hE).expect (fun x : ↥rt.I → U =>
        (FinProb.pi (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D b} =>
          rt.blockDist B hpos D K x b.1)).expect (fun y =>
            Φ (Sum.elim (rt.restrictX x D hDI)
              (rt.oldBlockAssemble B hn D D y)) x)) := hQexp.trans hQexp2
    _ = (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U => Φ (rt.phaseCoords D hDI ω) ω.1) :=
      rt.innerLaw_oldPi_expect_eq_innerPhaseLaw B hpos hE D hDI K hn Φ
    _ = (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U =>
          let l := rt.phaseCoords D hDI ω
          if l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
              (rt.phaseCoords D hDI)
          then rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 *
            (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn (rt.restrictX ω.1 D hDI)
              (rt.restrictRset (rt.I \ D) ω.2)).prob
              (Finset.univ.filter (fun wD : ↥(rt.Rset D) → U =>
                ω.1 v = q (rt.combineW D wD
                  (rt.restrictRset (rt.I \ D) ω.2))))
          else 0) := by
      congr 1

set_option maxHeartbeats 4000000 in
lemma acceptedMass_phaseFiber_atom_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (J : ↥(rt.components D)) (v : ↥rt.I) (hv : v.1 ∈ J.1)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hP : l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
      (rt.phaseCoords D hDI)) (a : U) :
    rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l ∩ Finset.univ.filter
        (fun ω : rt.Sample U => ω.1 v = a))
    ≤ (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l) := by
  classical
  obtain ⟨ω0, hω0event, hlc⟩ := Finset.mem_image.mp hP
  have hω0fiber : ω0 ∈ rt.phaseFiber D hDI l := rt.mem_phaseFiber.mpr hlc
  have hpred0 := (Finset.mem_filter.mp hω0event).2
  have hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J.1) J.2
      (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
    have hm := hpred0.2 J.1 J.2
    have hW := rt.localW_of_phaseFiber hω0fiber J
    have hB := rt.localB_of_phaseFiber hω0fiber J
    simpa [hW, hB] using hm
  by_cases hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.phaseFiber D hDI l)
  · let vJ : ↥J.1 := ⟨v.1, hv⟩
    have hxv : ∀ ω : rt.Sample U, rt.localX J.2 ω vJ = ω.1 v := by
      intro ω
      unfold localX restrictX
      change ω.1 ⟨v.1, rt.component_subset_I J.2 hv⟩ = ω.1 v
      congr 1
    have hl_local : l ∈ rt.localCoords D hDI J
        (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
      simp [localCoords]
    have hsub : rt.phaseFiber D hDI l ⊆
        rt.localEvent J.2 (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
      intro ω hω
      rw [rt.localEvent_eq_biUnion_phaseFiber D hDI J
        (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)]
      exact Finset.mem_biUnion.mpr ⟨l, hl_local, hω⟩
    have hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.localEvent J.2 (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)) :=
      lt_of_lt_of_le hF ((rt.innerPhaseLaw B hpos hE D K).prob_mono hsub)
    have hx0 : ω0.1 ∈ rt.innerFiber D hDI l := by
      have hmem := hω0fiber
      rw [rt.phaseFiber_eq_product] at hmem
      exact (Finset.mem_product.mp hmem).1
    have hatom := rt.acceptedMass_phaseFiber_prediction_le B hpos hE D hDI K h
      δ τ c0 hphase l ω0.1 hx0 J vJ (fun _ => a) hprob hmean
    have hfilter : Finset.univ.filter
        (fun ω : rt.Sample U => rt.localX J.2 ω vJ = a)
        = Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = a) := by
      apply Finset.filter_congr
      intro ω _
      rw [hxv ω]
    simpa only [hfilter] using hatom
  · have hF0 : (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.phaseFiber D hDI l) = 0 :=
      le_antisymm (le_of_not_gt hF)
        ((rt.innerPhaseLaw B hpos hE D K).prob_nonneg _)
    have h0 : rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩ Finset.univ.filter
          (fun ω : rt.Sample U => ω.1 v = a)) = 0 := by
      apply le_antisymm
      · calc
          rt.acceptedMass B hpos hE D hDI K h l
              (rt.phaseFiber D hDI l ∩ Finset.univ.filter
                (fun ω : rt.Sample U => ω.1 v = a))
              ≤ (rt.innerPhaseLaw B hpos hE D K).prob
                  (rt.phaseFiber D hDI l ∩ Finset.univ.filter
                    (fun ω : rt.Sample U => ω.1 v = a)) :=
                rt.acceptedMass_le_innerPhaseLaw_prob_of_set B hpos hE D hDI K h
                  δ τ c0 hphase l _
          _ ≤ (rt.innerPhaseLaw B hpos hE D K).prob
                (rt.phaseFiber D hDI l) :=
              (rt.innerPhaseLaw B hpos hE D K).prob_mono
                Finset.inter_subset_left
          _ = 0 := hF0
      · exact rt.acceptedMass_nonneg (B := B) (hpos := hpos) (hE := hE)
          (K := K) (h := h) (δ := δ) (τ := τ) (c0 := c0) (hphase := hphase)
          (l := l) _
    rw [h0]
    exact mul_nonneg (div_nonneg hphase.2.2.1 (le_of_lt hphase.1))
      (rt.acceptedMass_nonneg (B := B) (hpos := hpos) (hE := hE)
        (K := K) (h := h) (δ := δ) (τ := τ) (c0 := c0) (hphase := hphase)
        (l := l) _)

lemma innerPhaseLaw_expect_filter_phaseEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ) (Φ : rt.Sample U → ℝ) :
    (rt.innerPhaseLaw B hpos hE D K).expect
        (fun ω : rt.Sample U =>
          if ω ∈ rt.phaseEvent B hpos hE D hDI K h τ then Φ ω else 0)
    = ∑ l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image
          (rt.phaseCoords D hDI),
        ∑ ω ∈ rt.phaseFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω := by
  classical
  rw [FinProb.expect_indicator]
  let P : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI)
  have hunion : P.biUnion (fun l => rt.phaseFiber D hDI l) =
      rt.phaseEvent B hpos hE D hDI K h τ := by
    ext ω
    constructor
    · intro hω
      rcases Finset.mem_biUnion.mp hω with ⟨l, hl, hωf⟩
      have hlc : rt.phaseCoords D hDI ω = l := rt.mem_phaseFiber.mp hωf
      have hm : rt.phaseCoords D hDI ω ∈ P := by
        rw [hlc]
        exact hl
      exact (rt.mem_phaseEvent_iff_phaseCoords_mem_image B hpos hE D hDI K h τ ω).mpr hm
    · intro hω
      refine Finset.mem_biUnion.mpr
        ⟨rt.phaseCoords D hDI ω, ?_, rt.mem_phaseFiber.mpr rfl⟩
      exact Finset.mem_image.mpr ⟨ω, hω, rfl⟩
  have hdisj : ∀ l1 ∈ P, ∀ l2 ∈ P, l1 ≠ l2 →
      Disjoint (rt.phaseFiber D hDI l1) (rt.phaseFiber D hDI l2) := by
    intro l1 _ l2 _ hne
    exact rt.phaseFiber_disjoint hne
  have hL : (∑ ω ∈ rt.phaseEvent B hpos hE D hDI K h τ,
        (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω) =
      ∑ ω ∈ P.biUnion (fun l => rt.phaseFiber D hDI l),
        (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω := by
    rw [hunion]
  rw [hL, ← Finset.sum_biUnion hdisj]

lemma restrictX_of_phaseFiber
    {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l) :
    rt.restrictX ω.1 D hDI = fun d : ↥D => l (Sum.inl d) := by
  funext d
  exact congrFun (rt.mem_phaseFiber.mp hω) (Sum.inl d)

lemma restrictRset_of_phaseFiber
    {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l) :
    rt.restrictRset (rt.I \ D) ω.2 = fun r : ↥(rt.Rset (rt.I \ D)) => l (Sum.inr r) := by
  funext r
  exact congrFun (rt.mem_phaseFiber.mp hω) (Sum.inr r)

set_option maxHeartbeats 20000000 in
theorem acceptedAtomMass_phaseEvent_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (v : ↥rt.I) (hvD : v.1 ∉ D) (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q
    ≤ δ / τ := by
  classical
  let P : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI)
  let Φ : rt.Sample U → ℝ := fun ω =>
    rt.acceptanceProductOfInner B hpos D hDI K h
      (rt.phaseCoords D hDI ω) ω.1 *
      (rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn (rt.restrictX ω.1 D hDI)
        (rt.restrictRset (rt.I \ D) ω.2)).prob
        (Finset.univ.filter (fun wD : ↥(rt.Rset D) → U =>
          ω.1 v = q (rt.combineW D wD (rt.restrictRset (rt.I \ D) ω.2))))
  have hvI : v.1 ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨v.2, hvD⟩
  have hvUnion : v.1 ∈ (rt.components D).biUnion id := by
    rw [rt.biUnion_components D]
    exact hvI
  rcases Finset.mem_biUnion.mp hvUnion with ⟨J0, hJ0, hvJ0⟩
  let J : ↥(rt.components D) := ⟨J0, hJ0⟩
  have hvJ : v.1 ∈ J.1 := hvJ0
  have hA : rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn
      ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
        (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q
      = (rt.innerPhaseLaw B hpos hE D K).expect (fun ω : rt.Sample U =>
          if ω ∈ rt.phaseEvent B hpos hE D hDI K h τ then Φ ω else 0) := by
    rw [rt.acceptedAtomMass_phaseEvent_eq_innerPhaseLaw_expect (B := B)
      (hpos := hpos) (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h)
      (δ := δ) (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU)
      (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1)
      (r2 := r2) (hn := hn) (v := v) (q := q)]
    congr 1
    funext ω
    dsimp only [Φ]
    have hmem := rt.mem_phaseEvent_iff_phaseCoords_mem_image B hpos hE D hDI K h τ ω
    by_cases h1 : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ
    · have hP : rt.phaseCoords D hDI ω ∈ P := hmem.mp h1
      rw [if_pos hP, if_pos h1]
    · have hP : rt.phaseCoords D hDI ω ∉ P := by
        intro hp
        exact h1 (hmem.mpr hp)
      rw [if_neg hP, if_neg h1]
  have hper : ∀ l ∈ P,
      ∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω
      ≤ (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l) := by
    intro l hl
    let lD : ↥D → U := fun d => l (Sum.inl d)
    let lW : ↥(rt.Rset (rt.I \ D)) → U := fun r => l (Sum.inr r)
    let κl := rt.extraKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn lD lW
    let g : U → ℝ := fun a => κl.prob (Finset.univ.filter
      (fun wD : ↥(rt.Rset D) → U => a = q (rt.combineW D wD lW)))
    have hg_nonneg : ∀ a, 0 ≤ g a := fun a => κl.prob_nonneg _
    have hΦ : ∀ ω ∈ rt.phaseFiber D hDI l,
        Φ ω = rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 * g (ω.1 v) := by
      intro ω hω
      have hd := rt.restrictX_of_phaseFiber hω
      have hw := rt.restrictRset_of_phaseFiber hω
      have hlc := rt.mem_phaseFiber.mp hω
      dsimp only [Φ, g, κl, lD, lW]
      rw [hd, hw, hlc]
    have hfiber_sum :
        ∑ ω ∈ rt.phaseFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω
        = ∑ a : U, g a * rt.acceptedMass B hpos hE D hDI K h l
            (rt.phaseFiber D hDI l ∩ Finset.univ.filter
              (fun ω : rt.Sample U => ω.1 v = a)) := by
      calc
        ∑ ω ∈ rt.phaseFiber D hDI l,
            (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω
            = ∑ ω ∈ rt.phaseFiber D hDI l,
                (rt.innerPhaseLaw B hpos hE D K).mass ω *
                  (rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 * g (ω.1 v)) := by
              apply Finset.sum_congr rfl
              intro ω hω
              rw [hΦ ω hω]
        _ = ∑ a : U, g a * ∑ ω ∈ (rt.phaseFiber D hDI l).filter
                (fun ω : rt.Sample U => ω.1 v = a),
                (rt.innerPhaseLaw B hpos hE D K).mass ω *
                  rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 := by
              rw [← Finset.sum_fiberwise (rt.phaseFiber D hDI l)
                (fun ω : rt.Sample U => ω.1 v)
                (fun ω =>
                  (rt.innerPhaseLaw B hpos hE D K).mass ω *
                    (rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 *
                      g (ω.1 v)))]
              apply Finset.sum_congr rfl
              intro a _
              calc
                ∑ ω ∈ (rt.phaseFiber D hDI l).filter
                    (fun ω : rt.Sample U => ω.1 v = a),
                    (rt.innerPhaseLaw B hpos hE D K).mass ω *
                      (rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 *
                        g (ω.1 v))
                    = ∑ ω ∈ (rt.phaseFiber D hDI l).filter
                        (fun ω : rt.Sample U => ω.1 v = a),
                        (rt.innerPhaseLaw B hpos hE D K).mass ω *
                          rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 * g a := by
                        apply Finset.sum_congr rfl
                        intro ω hω
                        have hva : ω.1 v = a := (Finset.mem_filter.mp hω).2
                        rw [hva]
                        ring
                _ = (∑ ω ∈ (rt.phaseFiber D hDI l).filter
                        (fun ω : rt.Sample U => ω.1 v = a),
                        (rt.innerPhaseLaw B hpos hE D K).mass ω *
                          rt.acceptanceProductOfInner B hpos D hDI K h l ω.1) * g a := by
                        rw [← Finset.sum_mul]
                _ = g a * ∑ ω ∈ (rt.phaseFiber D hDI l).filter
                        (fun ω : rt.Sample U => ω.1 v = a),
                        (rt.innerPhaseLaw B hpos hE D K).mass ω *
                          rt.acceptanceProductOfInner B hpos D hDI K h l ω.1 := by
                        ring
        _ = ∑ a : U, g a * rt.acceptedMass B hpos hE D hDI K h l
              (rt.phaseFiber D hDI l ∩ Finset.univ.filter
                (fun ω : rt.Sample U => ω.1 v = a)) := by
              apply Finset.sum_congr rfl
              intro a _
              congr 1
              rw [show (rt.phaseFiber D hDI l).filter
                    (fun ω : rt.Sample U => ω.1 v = a)
                  = rt.phaseFiber D hDI l ∩ Finset.univ.filter
                    (fun ω : rt.Sample U => ω.1 v = a) from by
                ext ω
                simp]
              unfold acceptedMass
              apply Finset.sum_congr rfl
              intro ω _
              rw [rt.acceptanceProduct_eq_ofInner]
    have hsumg : ∑ a : U, g a = 1 := by
      let f : (↥(rt.Rset D) → U) → U := fun wD => q (rt.combineW D wD lW)
      have hmap : ∀ a : U, g a = (κl.map f).mass a := by
        intro a
        dsimp only [g]
        have hfilter : Finset.univ.filter
            (fun wD : ↥(rt.Rset D) → U => a = q (rt.combineW D wD lW))
            = Finset.univ.filter
              (fun wD : ↥(rt.Rset D) → U => f wD ∈ ({a} : Finset U)) := by
          apply Finset.filter_congr
          intro wD _
          simp [f, eq_comm]
        rw [hfilter]
        rw [FinProb.prob_preimage_eq_map_prob (p := κl) (f := f) (S := {a})]
        simp [FinProb.prob]
      simp_rw [hmap]
      exact (κl.map f).sum_mass
    calc
      ∑ ω ∈ rt.phaseFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω
          = ∑ a : U, g a * rt.acceptedMass B hpos hE D hDI K h l
              (rt.phaseFiber D hDI l ∩ Finset.univ.filter
                (fun ω : rt.Sample U => ω.1 v = a)) := hfiber_sum
      _ ≤ ∑ a : U, g a * ((δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
            (rt.phaseFiber D hDI l)) := by
            apply Finset.sum_le_sum
            intro a _
            apply mul_le_mul_of_nonneg_left _ (hg_nonneg a)
            exact rt.acceptedMass_phaseFiber_atom_le B hpos hE D hDI K h δ τ c0
              hphase J v hvJ l hl a
      _ = (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
            (rt.phaseFiber D hDI l) := by
            rw [← Finset.sum_mul]
            rw [hsumg, one_mul]
  have hsumA : ∑ l ∈ P, rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l) ≤ 1 := by
    let Q : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
      (Finset.univ : Finset (rt.Sample U)).image (rt.phaseCoords D hDI)
    have hdisjQ : ∀ l1 ∈ Q, ∀ l2 ∈ Q, l1 ≠ l2 →
        Disjoint (rt.phaseFiber D hDI l1) (rt.phaseFiber D hDI l2) := by
      intro l1 _ l2 _ hne
      exact rt.phaseFiber_disjoint hne
    have hfull : (∑ l ∈ Q, (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.phaseFiber D hDI l)) = 1 := by
      delta FinProb.prob
      rw [← Finset.sum_biUnion hdisjQ]
      have hunion : Q.biUnion (fun l => rt.phaseFiber D hDI l) =
          Finset.univ := by
        ext ω
        constructor
        · intro _
          exact Finset.mem_univ ω
        · intro _
          refine Finset.mem_biUnion.mpr
            ⟨rt.phaseCoords D hDI ω, ?_, rt.mem_phaseFiber.mpr rfl⟩
          exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
      rw [hunion]
      exact (rt.innerPhaseLaw B hpos hE D K).sum_mass
    calc
      ∑ l ∈ P, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l)
          ≤ ∑ l ∈ P, (rt.innerPhaseLaw B hpos hE D K).prob
              (rt.phaseFiber D hDI l) := by
            apply Finset.sum_le_sum
            intro l _
            exact rt.acceptedMass_le_innerPhaseLaw_prob_of_set B hpos hE D hDI K h
              δ τ c0 hphase l (rt.phaseFiber D hDI l)
      _ ≤ ∑ l ∈ Q, (rt.innerPhaseLaw B hpos hE D K).prob
            (rt.phaseFiber D hDI l) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro l hl
              rcases Finset.mem_image.mp hl with ⟨ω, hω, rfl⟩
              exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
            · intro l _ _
              exact (rt.innerPhaseLaw B hpos hE D K).prob_nonneg _
      _ = 1 := hfull
  have hδτ : 0 ≤ δ / τ := div_nonneg hphase.2.2.1 (le_of_lt hphase.1)
  calc
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q
        = ∑ l ∈ P, ∑ ω ∈ rt.phaseFiber D hDI l,
            (rt.innerPhaseLaw B hpos hE D K).mass ω * Φ ω := by
          rw [hA, rt.innerPhaseLaw_expect_filter_phaseEvent B hpos hE D hDI K h τ Φ]
    _ ≤ ∑ l ∈ P, (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l) := by
          apply Finset.sum_le_sum
          intro l hl
          exact hper l hl
    _ = (δ / τ) * ∑ l ∈ P, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l) := by
          rw [Finset.mul_sum]
    _ ≤ (δ / τ) * 1 := mul_le_mul_of_nonneg_left hsumA hδτ
    _ = δ / τ := mul_one _

theorem acceptedAtomMass_acceptanceEvent_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (ε : ℝ) (v : ↥rt.I) (hvD : v.1 ∉ D) (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn
        (rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB) v q
    ≤ δ / τ := by
  exact le_trans
    (rt.acceptedAtomMass_acceptanceEvent_le_phaseEvent_sample (B := B)
      (hpos := hpos) (hE := hE) (D := D) (hDI := hDI) (K := K) (h := h)
      (δ := δ) (τ := τ) (c0 := c0) (hphase := hphase) (hU := hU)
      (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1)
      (r2 := r2) (hn := hn) (ε := ε) (v := v) (q := q))
    (rt.acceptedAtomMass_phaseEvent_le (B := B) (hpos := hpos) (hE := hE)
      (D := D) (hDI := hDI) (K := K) (h := h) (δ := δ) (τ := τ) (c0 := c0)
      (hphase := hphase) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
      (hyB := hyB) (r1 := r1) (r2 := r2) (hn := hn) (v := v) (hvD := hvD)
      (q := q))

end LeafRootedTree

end LeafCondition
