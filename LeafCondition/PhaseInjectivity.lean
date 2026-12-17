import LeafCondition.PhaseClassHomSupport
import LeafCondition.PhaseRootOldCollisionSharp
import Mathlib

/-!
# Collision routing for non-injective full maps

On the phase event the retained coordinates `(X_D, W_{I\setminus D})` are
distinct, and on the accepted mass every old component is locally embedded.
Every other collision is assigned to one of the collision events whose accepted
mass was bounded in `PhaseFactorization`, `PhaseCollisionBounds` and
`PhaseClassHomSupport`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

lemma sum_le_sum_of_forall_ne_zero_mem {α : Type*} [DecidableEq α]
    {S T : Finset α} {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x ∈ S, w x ≠ 0 → x ∈ T) :
    ∑ x ∈ S, w x ≤ ∑ x ∈ T, w x := by
  classical
  have hfilter : ∑ x ∈ S.filter (fun x => w x ≠ 0), w x = ∑ x ∈ S, w x :=
    Finset.sum_filter_of_ne (fun x _ hne => hne)
  have hsub : S.filter (fun x => w x ≠ 0) ⊆ T := by
    intro x hx
    exact h x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hle : ∑ x ∈ S.filter (fun x => w x ≠ 0), w x ≤ ∑ x ∈ T, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
  linarith

lemma sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s ∪ t, w x ≤ ∑ x ∈ s, w x + ∑ x ∈ t, w x := by
  classical
  have hdisj : Disjoint s (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hset : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hset, Finset.sum_union hdisj]
  have hle : ∑ x ∈ t \ s, w x ≤ ∑ x ∈ t, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun x _ _ => hw x)
  linarith

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def oldDataCollisionEvent {D : Finset V} (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D)) (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    Finset (rt.Sample U) :=
  rt.oldCollisionEvent D hDI l ∪
    rt.oldLCollisionEvent D hDI l ∪
    rt.newRootLCollisionEventExcl D hDI r1 r2 l ∪
    rt.newRootOldCollisionEventExcl D hDI r1 r2 l ∪
    rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l

noncomputable def collisionEvent {D : Finset V} (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D)) (Uset : Finset V) (yI : ↥rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    Finset (rt.ExtSample U Uset yI) :=
  rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI ∪
    rt.selectedRootCollisionEvent r1 r2 Uset yI

lemma mem_oldEventLift_of_mem {Uset : Finset V} {yI : ↥rt.I}
    {E : Finset (rt.Sample U)} {s : rt.ExtSample U Uset yI}
    (h : s.1 ∈ E) : s ∈ rt.oldEventLift E Uset yI := by
  classical
  change s ∈ (Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
    (fun s => s.1 ∈ E)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

lemma mem_collisionEvent_of_old_or_selected {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (s : rt.ExtSample U Uset yI)
    (h : s.1 ∈ rt.oldDataCollisionEvent hDI r1 r2 l ∨
      s ∈ rt.selectedRootCollisionEvent r1 r2 Uset yI) :
    s ∈ rt.collisionEvent hDI r1 r2 Uset yI l := by
  classical
  have hset : rt.collisionEvent hDI r1 r2 Uset yI l =
      rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI ∪
        rt.selectedRootCollisionEvent r1 r2 Uset yI := rfl
  rw [hset, Finset.mem_union]
  rcases h with hOld | hSel
  · left
    exact rt.mem_oldEventLift_of_mem hOld
  · right
    exact hSel

lemma oldDataCollisionEvent_eq {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.oldDataCollisionEvent hDI r1 r2 l =
      rt.oldCollisionEvent D hDI l ∪ rt.oldLCollisionEvent D hDI l ∪
        rt.newRootLCollisionEventExcl D hDI r1 r2 l ∪
        rt.newRootOldCollisionEventExcl D hDI r1 r2 l ∪
        rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l := rfl

lemma pairEventOfIndex_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (p : rt.PairIndex D) (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.pairEventOfIndex D hDI l p) ↔
      ((x, w') ∈ rt.pairEventOfIndex D hDI l p) := by
  classical
  have hset : rt.pairEventOfIndex D hDI l p =
      (rt.phaseFiber D hDI l).filter
        (fun ω => rt.localX p.1.2 ω p.2.2.1 = rt.localX p.2.1.2 ω p.2.2.2) := rfl
  rw [hset]
  constructor
  · intro hω
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mp hω.1, hω.2⟩
  · intro hω
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mpr hω.1, hω.2⟩

lemma oldCollisionEvent_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.oldCollisionEvent D hDI l) ↔
      ((x, w') ∈ rt.oldCollisionEvent D hDI l) := by
  classical
  have hset : rt.oldCollisionEvent D hDI l =
      (Finset.univ : Finset (rt.PairIndex D)).biUnion
        (fun p => if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅) := rfl
  rw [hset]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  apply exists_congr
  intro p
  by_cases hp : p.1 ≠ p.2.1
  · rw [if_pos hp]
    exact rt.pairEventOfIndex_sameOtherBlocks r1 r2 p x h
  · rw [if_neg hp]
    simp

lemma oldLCollisionEvent_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.oldLCollisionEvent D hDI l) ↔
      ((x, w') ∈ rt.oldLCollisionEvent D hDI l) := by
  classical
  have hset : rt.oldLCollisionEvent D hDI l =
      (Finset.univ : Finset (rt.OldLIndex D)).biUnion
        (fun p => rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2)) := rfl
  rw [hset]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  apply exists_congr
  intro p
  exact rt.oneAtomEvent_sameOtherBlocks r1 r2 l p.1 p.2.1 (l p.2.2) x h

set_option maxHeartbeats 1000000 in
-- the union has five components; the two directions are routed componentwise
lemma oldDataCollisionEvent_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.oldDataCollisionEvent hDI r1 r2 l) ↔
      ((x, w') ∈ rt.oldDataCollisionEvent hDI r1 r2 l) := by
  have h1 := rt.oldCollisionEvent_sameOtherBlocks (D := D) (hDI := hDI) (l := l) r1 r2 x h
  have h2 := rt.oldLCollisionEvent_sameOtherBlocks (D := D) (hDI := hDI) (l := l) r1 r2 x h
  have h3 := rt.newRootLCollisionEventExcl_sameOtherBlocks (D := D) (hDI := hDI) r1 r2 l x h
  have h4 := rt.newRootOldCollisionEventExcl_sameOtherBlocks (D := D) (hDI := hDI) r1 r2 l x h
  have h5 := rt.newRootNewRootCollisionEventExcl_sameOtherBlocks (D := D) (hDI := hDI) r1 r2 l x h
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  simp only [Finset.mem_union, or_assoc]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl (h1.mp h)
    · exact Or.inr (Or.inl (h2.mp h))
    · exact Or.inr (Or.inr (Or.inl (h3.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h4.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h5.mp h))))
  · rintro (h | h | h | h | h)
    · exact Or.inl (h1.mpr h)
    · exact Or.inr (Or.inl (h2.mpr h))
    · exact Or.inr (Or.inr (Or.inl (h3.mpr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h4.mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h5.mpr h))))

set_option maxHeartbeats 1000000 in
lemma oldCollisionEvent_extendedAcceptedMass_eq {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l
        (rt.liftedFiber D hDI Uset yI l ∩
          rt.oldEventLift (rt.oldCollisionEvent D hDI l) Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩ rt.oldCollisionEvent D hDI l) := by
  exact rt.extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass (D := D)
    (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    l rdata0 (rt.oldCollisionEvent D hDI l)
    (fun x w w' h => rt.oldCollisionEvent_sameOtherBlocks r1 r2 x h)

set_option maxHeartbeats 1000000 in
lemma oldLCollisionEvent_extendedAcceptedMass_eq {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l
        (rt.liftedFiber D hDI Uset yI l ∩
          rt.oldEventLift (rt.oldLCollisionEvent D hDI l) Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩ rt.oldLCollisionEvent D hDI l) := by
  exact rt.extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass (D := D)
    (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    l rdata0 (rt.oldLCollisionEvent D hDI l)
    (fun x w w' h => rt.oldLCollisionEvent_sameOtherBlocks r1 r2 x h)

set_option maxHeartbeats 1000000 in
lemma oldDataCollisionEvent_extendedAcceptedMass_eq {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l
        (rt.liftedFiber D hDI Uset yI l ∩
          rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩ rt.oldDataCollisionEvent hDI r1 r2 l) := by
  exact rt.extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass (D := D)
    (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    l rdata0 (rt.oldDataCollisionEvent hDI r1 r2 l)
    (fun x w w' h => rt.oldDataCollisionEvent_sameOtherBlocks r1 r2 x h)

lemma acceptedMass_union_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (S T : Finset (rt.Sample U)) :
    rt.acceptedMass B hpos hE D hDI K h l (S ∪ T) ≤
      rt.acceptedMass B hpos hE D hDI K h l S +
        rt.acceptedMass B hpos hE D hDI K h l T := by
  delta acceptedMass
  exact LeafCondition.sum_union_le (α := rt.Sample U) (s := S) (t := T)
    (fun ω => mul_nonneg
      (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω))

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_union_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S T : Finset (rt.ExtSample U Uset yI)) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (S ∪ T) ≤
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn l S +
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn l T := by
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  delta extendedAcceptedMass
  exact LeafCondition.sum_union_le (α := rt.ExtSample U Uset yI) (s := S) (t := T)
    (fun s => mul_nonneg
      (FinProb.mass_nonneg (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn) s)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l s.1))

lemma localX_eq_fullMap {D : Finset V}
    (J : Finset V) (hJ : J ∈ rt.components D) (ω : rt.Sample U)
    (u : V) (huJ : u ∈ J) :
    rt.localX hJ ω ⟨u, huJ⟩ = rt.fullMap ω u := by
  rw [rt.localX_apply_eq J hJ ω u huJ]
  exact (rt.fullMap_inner (u := ⟨u, rt.component_subset_I hJ huJ⟩) ω).symm

lemma phaseCoords_inl_eq_fullMap {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l) {d : V} (hd : d ∈ D) :
    l (Sum.inl ⟨d, hd⟩) = rt.fullMap ω d := by
  have hcoord := rt.mem_phaseFiber.mp hω
  rw [← hcoord]
  change ω.1 ⟨d, hDI hd⟩ = rt.fullMap ω d
  exact (rt.fullMap_inner (u := ⟨d, hDI hd⟩) ω).symm

lemma phaseCoords_inr_eq_fullMap {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l) {r : ↥rt.R}
    (hr : r.1 ∈ rt.Rset (rt.I \ D)) :
    l (Sum.inr ⟨r.1, hr⟩) = rt.fullMap ω r.1 := by
  have hcoord := rt.mem_phaseFiber.mp hω
  rw [← hcoord]
  change ω.2 ⟨r.1, rt.Rset_subset_R (rt.I \ D) hr⟩ = rt.fullMap ω r.1
  have hsub : (⟨r.1, rt.Rset_subset_R (rt.I \ D) hr⟩ : ↥rt.R) = r := Subtype.ext rfl
  rw [hsub]
  exact (rt.fullMap_root (r := r) ω).symm

lemma rootDBlocks_eq_const_of_fullMap {D : Finset V} (r : ↥(rt.Rset D))
    (ω : rt.Sample U) (a : U) (hval : rt.fullMap ω r.1 = a) :
    rt.rootDBlocks D ω.2 r = rt.constBlock D r a := by
  funext z
  have hz := (rt.mem_rootBlockIndex_inr D r z.1).mp z.2
  have hv : (z.1).1 = r.1 := by rw [hz]
  change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) ω.2) (Sum.inr r) z = a
  rw [LeafCondition.blockEquiv_apply]
  change ω.2 z.1 = a
  rw [← rt.fullMap_root (r := z.1) ω, hv]
  exact hval

lemma mem_oldCollisionEvent_of_pair {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (J J' : ↥(rt.components D)) (hne : J ≠ J')
    {u v : V} (huJ : u ∈ J.1) (hvJ' : v ∈ J'.1) {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l)
    (hcoll : rt.fullMap ω u = rt.fullMap ω v) :
    ω ∈ rt.oldCollisionEvent D hDI l := by
  classical
  let p : rt.PairIndex D := ⟨J, ⟨J', ⟨⟨u, huJ⟩, ⟨v, hvJ'⟩⟩⟩⟩
  change ω ∈ (Finset.univ : Finset (rt.PairIndex D)).biUnion
    (fun p => if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅)
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  rw [if_pos (show p.1 ≠ p.2.1 from hne)]
  change ω ∈ (rt.phaseFiber D hDI l).filter
    (fun ω => rt.localX J.2 ω ⟨u, huJ⟩ = rt.localX J'.2 ω ⟨v, hvJ'⟩)
  refine Finset.mem_filter.mpr ⟨hω, ?_⟩
  rw [rt.localX_eq_fullMap J.1 J.2 ω u huJ,
    rt.localX_eq_fullMap J'.1 J'.2 ω v hvJ']
  exact hcoll

lemma mem_oldLCollisionEvent_of_atom {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (J : ↥(rt.components D)) {u : V} (huJ : u ∈ J.1)
    (q : ↥D ⊕ ↥(rt.Rset (rt.I \ D))) {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l)
    (hu : rt.localX J.2 ω ⟨u, huJ⟩ = l q) :
    ω ∈ rt.oldLCollisionEvent D hDI l := by
  classical
  let p : rt.OldLIndex D := ⟨J, ⟨⟨u, huJ⟩, q⟩⟩
  change ω ∈ (Finset.univ : Finset (rt.OldLIndex D)).biUnion
    (fun p => rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2))
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  change ω ∈ (rt.phaseFiber D hDI l).filter
    (fun ω => rt.localX J.2 ω ⟨u, huJ⟩ = l q)
  exact Finset.mem_filter.mpr ⟨hω, hu⟩

set_option maxHeartbeats 1000000 in
lemma mem_newRootLCollisionEventExcl_of_atom {D : Finset V} {hDI : D ⊆ rt.I}
    {r1 r2 : ↥(rt.Rset D)} {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (rD : rt.OtherNewRoot D r1 r2)
    (q : ↥D ⊕ ↥(rt.Rset (rt.I \ D))) {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l)
    (hval : rt.rootDBlocks D ω.2 rD.1 = rt.constBlock D rD.1 (l q)) :
    ω ∈ rt.newRootLCollisionEventExcl D hDI r1 r2 l := by
  classical
  let p : rt.NewRootLIndexExcl D r1 r2 := ⟨rD, q⟩
  have hEx : rt.newRootLCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootLIndexExcl D r1 r2)).biUnion
        (fun p => (rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1.1 = rt.constBlock D p.1.1 (l p.2))) := rfl
  rw [hEx]
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  exact Finset.mem_filter.mpr ⟨hω, hval⟩

set_option maxHeartbeats 1000000 in
lemma mem_newRootOldCollisionEventExcl_of_atom {D : Finset V} {hDI : D ⊆ rt.I}
    {r1 r2 : ↥(rt.Rset D)} {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (rD : rt.OtherNewRoot D r1 r2) (J : ↥(rt.components D))
    {u : V} (huJ : u ∈ J.1) (a : U) {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l)
    (hxu : rt.localX J.2 ω ⟨u, huJ⟩ = a)
    (hval : rt.rootDBlocks D ω.2 rD.1 = rt.constBlock D rD.1 a) :
    ω ∈ rt.newRootOldCollisionEventExcl D hDI r1 r2 l := by
  classical
  let p : rt.NewRootOldIndexExcl (U := U) D r1 r2 :=
    ⟨rD, ⟨J, ⟨⟨u, huJ⟩, a⟩⟩⟩
  have hEx : rt.newRootOldCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootOldIndexExcl (U := U) D r1 r2)).biUnion
        (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1.1 = rt.constBlock D p.1.1 p.2.2.2)) := rfl
  rw [hEx]
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, hval⟩
  have hEx2 : rt.oneAtomEvent D hDI l J ⟨u, huJ⟩ a =
      (rt.phaseFiber D hDI l).filter (fun ω => rt.localX J.2 ω ⟨u, huJ⟩ = a) := rfl
  rw [hEx2]
  exact Finset.mem_filter.mpr ⟨hω, hxu⟩

set_option maxHeartbeats 1000000 in
lemma mem_newRootNewRootCollisionEventExcl_of_atom {D : Finset V} {hDI : D ⊆ rt.I}
    {r1 r2 : ↥(rt.Rset D)} {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (rD sD : rt.OtherNewRoot D r1 r2) (hne : rD ≠ sD)
    {a : U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l)
    (hval1 : rt.rootDBlocks D ω.2 rD.1 = rt.constBlock D rD.1 a)
    (hval2 : rt.rootDBlocks D ω.2 sD.1 = rt.constBlock D sD.1 a) :
    ω ∈ rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l := by
  classical
  let p : rt.NewRootPairIndexExcl D r1 r2 := ⟨rD, sD⟩
  have hEx : rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootPairIndexExcl D r1 r2)).biUnion
        (fun p => if p.1.1 = p.2.1 then ∅ else
          rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1) := rfl
  rw [hEx]
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
  have hne' : p.1.1 ≠ p.2.1 := by
    intro h
    exact hne (Subtype.ext h)
  rw [if_neg hne']
  have hEx2 : rt.newRootPairCollisionEvent D hDI l rD.1 sD.1 =
      (Finset.univ : Finset U).biUnion
        (fun a => (rt.phaseFiber D hDI l).filter (fun ω =>
          rt.rootDBlocks D ω.2 rD.1 = rt.constBlock D rD.1 a ∧
          rt.rootDBlocks D ω.2 sD.1 = rt.constBlock D sD.1 a)) := rfl
  rw [hEx2]
  refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
  exact Finset.mem_filter.mpr ⟨hω, hval1, hval2⟩

lemma mem_selectedRootCollisionEvent_of_collision {D : Finset V}
    (r1 r2 : ↥(rt.Rset D)) (Uset : Finset V) (yI : ↥rt.I)
    (s : rt.ExtSample U Uset yI) {u v : V} (huv : u ≠ v)
    (hcoll : rt.fullMap s.1 u = rt.fullMap s.1 v)
    (hsel : u = r1.1 ∨ u = r2.1 ∨ v = r1.1 ∨ v = r2.1) :
    s ∈ rt.selectedRootCollisionEvent r1 r2 Uset yI := by
  classical
  rw [rt.mem_selectedRootCollisionEvent]
  dsimp only
  have h1 : s.1.2 ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = rt.fullMap s.1 r1.1 :=
    (rt.fullMap_root (r := ⟨r1.1, rt.Rset_subset_R D r1.2⟩) s.1).symm
  have h2 : s.1.2 ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = rt.fullMap s.1 r2.1 :=
    (rt.fullMap_root (r := ⟨r2.1, rt.Rset_subset_R D r2.2⟩) s.1).symm
  rcases hsel with hu1 | hu2 | hv1 | hv2
  · subst hu1
    by_cases hv2 : v = r2.1
    · subst hv2
      right
      right
      rw [h1, h2]
      exact hcoll
    · left
      refine Finset.mem_image.mpr ⟨v, ?_, ?_⟩
      · simp [huv.symm, hv2]
      · rw [h1]
        exact hcoll.symm
  · subst hu2
    by_cases hv1 : v = r1.1
    · subst hv1
      right
      right
      rw [h1, h2]
      exact hcoll.symm
    · right
      left
      refine Finset.mem_image.mpr ⟨v, ?_, ?_⟩
      · simp [huv.symm, hv1]
      · rw [h2]
        exact hcoll.symm
  · subst hv1
    by_cases hu2 : u = r2.1
    · subst hu2
      right
      right
      rw [h1, h2]
      exact hcoll.symm
    · left
      refine Finset.mem_image.mpr ⟨u, ?_, ?_⟩
      · simp [huv, hu2]
      · rw [h1]
        exact hcoll
  · subst hv2
    by_cases hu1 : u = r1.1
    · subst hu1
      right
      right
      rw [h1, h2]
      exact hcoll
    · right
      left
      refine Finset.mem_image.mpr ⟨u, ?_, ?_⟩
      · simp [huv, hu1]
      · rw [h2]
        exact hcoll

lemma mem_oldDataCollisionEvent_of_oldCollision {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {ω : rt.Sample U} (h : ω ∈ rt.oldCollisionEvent D hDI l) :
    ω ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  simp only [Finset.mem_union]
  tauto

lemma mem_oldDataCollisionEvent_of_oldL {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {ω : rt.Sample U} (h : ω ∈ rt.oldLCollisionEvent D hDI l) :
    ω ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  simp only [Finset.mem_union]
  tauto

lemma mem_oldDataCollisionEvent_of_newRootL {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {ω : rt.Sample U} (h : ω ∈ rt.newRootLCollisionEventExcl D hDI r1 r2 l) :
    ω ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  simp only [Finset.mem_union]
  tauto

lemma mem_oldDataCollisionEvent_of_newRootOld {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {ω : rt.Sample U} (h : ω ∈ rt.newRootOldCollisionEventExcl D hDI r1 r2 l) :
    ω ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  simp only [Finset.mem_union]
  tauto

lemma mem_oldDataCollisionEvent_of_newRootNewRoot {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {ω : rt.Sample U} (h : ω ∈ rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l) :
    ω ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  simp only [Finset.mem_union]
  tauto

set_option maxHeartbeats 1000000 in
lemma mem_oldDataCollisionEvent_of_inner_root {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (s : rt.ExtSample U Uset yI)
    (hω : s.1 ∈ rt.phaseFiber D hDI l)
    (hphaseInj : Function.Injective (rt.phaseCoords D hDI s.1))
    {a b : V} (haI : a ∈ rt.I) (hbR : b ∈ rt.R)
    (hb1 : b ≠ r1.1) (hb2 : b ≠ r2.1)
    (hcoll : rt.fullMap s.1 a = rt.fullMap s.1 b) :
    s.1 ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  classical
  by_cases haD : a ∈ D
  · by_cases hbD : b ∈ rt.Rset D
    · let rD0 : ↥(rt.Rset D) := ⟨b, hbD⟩
      have hr1 : rD0 ≠ r1 := by
        intro h
        exact hb1 (congrArg Subtype.val h)
      have hr2 : rD0 ≠ r2 := by
        intro h
        exact hb2 (congrArg Subtype.val h)
      let rD : rt.OtherNewRoot D r1 r2 := ⟨rD0, hr1, hr2⟩
      have hval : rt.fullMap s.1 rD.1.1 = l (Sum.inl ⟨a, haD⟩) := by
        rw [show rD.1.1 = b from rfl, ← hcoll]
        exact (rt.phaseCoords_inl_eq_fullMap hω haD).symm
      have hblocks := rt.rootDBlocks_eq_const_of_fullMap rD.1 s.1
        (l (Sum.inl ⟨a, haD⟩)) hval
      exact rt.mem_oldDataCollisionEvent_of_newRootL r1 r2
        (rt.mem_newRootLCollisionEventExcl_of_atom rD (Sum.inl ⟨a, haD⟩) hω hblocks)
    · have hbRset : b ∈ rt.Rset (rt.I \ D) := by
        have h := rt.Rset_union_sdiff D
        have hb : b ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by rwa [h]
        exact (Finset.mem_union.mp hb).resolve_left hbD
      have hcoord := rt.mem_phaseFiber.mp hω
      have hpc : rt.phaseCoords D hDI s.1 (Sum.inl ⟨a, haD⟩) =
          rt.phaseCoords D hDI s.1 (Sum.inr ⟨b, hbRset⟩) := by
        rw [hcoord, rt.phaseCoords_inl_eq_fullMap hω haD,
          rt.phaseCoords_inr_eq_fullMap hω (r := ⟨b, hbR⟩) hbRset]
        exact hcoll
      cases hphaseInj hpc
  · have haID : a ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨haI, haD⟩
    obtain ⟨J, hJ, haJ⟩ := rt.exists_component_mem haID
    let Jc : ↥(rt.components D) := ⟨J, hJ⟩
    by_cases hbD : b ∈ rt.Rset D
    · let rD0 : ↥(rt.Rset D) := ⟨b, hbD⟩
      have hr1 : rD0 ≠ r1 := by
        intro h
        exact hb1 (congrArg Subtype.val h)
      have hr2 : rD0 ≠ r2 := by
        intro h
        exact hb2 (congrArg Subtype.val h)
      let rD : rt.OtherNewRoot D r1 r2 := ⟨rD0, hr1, hr2⟩
      have hval : rt.fullMap s.1 rD.1.1 = rt.fullMap s.1 a := by
        rw [show rD.1.1 = b from rfl]
        exact hcoll.symm
      have hblocks := rt.rootDBlocks_eq_const_of_fullMap rD.1 s.1
        (rt.fullMap s.1 a) hval
      have hxu := rt.localX_eq_fullMap J hJ s.1 a haJ
      exact rt.mem_oldDataCollisionEvent_of_newRootOld r1 r2
        (rt.mem_newRootOldCollisionEventExcl_of_atom rD Jc haJ (rt.fullMap s.1 a)
          hω hxu hblocks)
    · have hbRset : b ∈ rt.Rset (rt.I \ D) := by
        have h := rt.Rset_union_sdiff D
        have hb : b ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by rwa [h]
        exact (Finset.mem_union.mp hb).resolve_left hbD
      have hloc : rt.localX Jc.2 s.1 ⟨a, haJ⟩ = l (Sum.inr ⟨b, hbRset⟩) := by
        rw [rt.localX_eq_fullMap J hJ s.1 a haJ, hcoll]
        exact (rt.phaseCoords_inr_eq_fullMap hω (r := ⟨b, hbR⟩) hbRset).symm
      exact rt.mem_oldDataCollisionEvent_of_oldL r1 r2
        (rt.mem_oldLCollisionEvent_of_atom Jc haJ (Sum.inr ⟨b, hbRset⟩) hω hloc)

set_option maxHeartbeats 1000000 in
lemma mem_oldDataCollisionEvent_of_root_root {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D)) {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (s : rt.ExtSample U Uset yI)
    (hω : s.1 ∈ rt.phaseFiber D hDI l)
    (hphaseInj : Function.Injective (rt.phaseCoords D hDI s.1))
    {a b : V} (haR : a ∈ rt.R) (hbR : b ∈ rt.R)
    (ha1 : a ≠ r1.1) (ha2 : a ≠ r2.1) (hb1 : b ≠ r1.1) (hb2 : b ≠ r2.1)
    (hne : a ≠ b) (hcoll : rt.fullMap s.1 a = rt.fullMap s.1 b) :
    s.1 ∈ rt.oldDataCollisionEvent hDI r1 r2 l := by
  classical
  by_cases haD : a ∈ rt.Rset D
  · by_cases hbD : b ∈ rt.Rset D
    · let aD0 : ↥(rt.Rset D) := ⟨a, haD⟩
      have ha1' : aD0 ≠ r1 := by
        intro h
        exact ha1 (congrArg Subtype.val h)
      have ha2' : aD0 ≠ r2 := by
        intro h
        exact ha2 (congrArg Subtype.val h)
      let aD : rt.OtherNewRoot D r1 r2 := ⟨aD0, ha1', ha2'⟩
      let bD0 : ↥(rt.Rset D) := ⟨b, hbD⟩
      have hb1' : bD0 ≠ r1 := by
        intro h
        exact hb1 (congrArg Subtype.val h)
      have hb2' : bD0 ≠ r2 := by
        intro h
        exact hb2 (congrArg Subtype.val h)
      let bD : rt.OtherNewRoot D r1 r2 := ⟨bD0, hb1', hb2'⟩
      have hneD : aD ≠ bD := by
        intro h
        have hval : aD.1.1 = bD.1.1 :=
          congrArg (fun z : rt.OtherNewRoot D r1 r2 => z.1.1) h
        exact hne (by simpa [aD, bD, aD0, bD0] using hval)
      have hvalA : rt.rootDBlocks D s.1.2 aD.1 =
          rt.constBlock D aD.1 (rt.fullMap s.1 a) :=
        rt.rootDBlocks_eq_const_of_fullMap aD.1 s.1 (rt.fullMap s.1 a) rfl
      have hvalB : rt.rootDBlocks D s.1.2 bD.1 =
          rt.constBlock D bD.1 (rt.fullMap s.1 a) :=
        rt.rootDBlocks_eq_const_of_fullMap bD.1 s.1 (rt.fullMap s.1 a) hcoll.symm
      exact rt.mem_oldDataCollisionEvent_of_newRootNewRoot r1 r2
        (rt.mem_newRootNewRootCollisionEventExcl_of_atom aD bD hneD hω hvalA hvalB)
    · have hbL : b ∈ rt.Rset (rt.I \ D) := by
        have h := rt.Rset_union_sdiff D
        have hb : b ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by rwa [h]
        exact (Finset.mem_union.mp hb).resolve_left hbD
      let aD0 : ↥(rt.Rset D) := ⟨a, haD⟩
      have ha1' : aD0 ≠ r1 := by
        intro h
        exact ha1 (congrArg Subtype.val h)
      have ha2' : aD0 ≠ r2 := by
        intro h
        exact ha2 (congrArg Subtype.val h)
      let aD : rt.OtherNewRoot D r1 r2 := ⟨aD0, ha1', ha2'⟩
      have hval : rt.rootDBlocks D s.1.2 aD.1 =
          rt.constBlock D aD.1 (l (Sum.inr ⟨b, hbL⟩)) := by
        apply rt.rootDBlocks_eq_const_of_fullMap aD.1 s.1 (l (Sum.inr ⟨b, hbL⟩))
        rw [show aD.1.1 = a from rfl]
        exact hcoll.trans (rt.phaseCoords_inr_eq_fullMap hω (r := ⟨b, hbR⟩) hbL).symm
      exact rt.mem_oldDataCollisionEvent_of_newRootL r1 r2
        (rt.mem_newRootLCollisionEventExcl_of_atom aD (Sum.inr ⟨b, hbL⟩) hω hval)
  · have haL : a ∈ rt.Rset (rt.I \ D) := by
      have h := rt.Rset_union_sdiff D
      have ha : a ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by rwa [h]
      exact (Finset.mem_union.mp ha).resolve_left haD
    by_cases hbD : b ∈ rt.Rset D
    · let bD0 : ↥(rt.Rset D) := ⟨b, hbD⟩
      have hb1' : bD0 ≠ r1 := by
        intro h
        exact hb1 (congrArg Subtype.val h)
      have hb2' : bD0 ≠ r2 := by
        intro h
        exact hb2 (congrArg Subtype.val h)
      let bD : rt.OtherNewRoot D r1 r2 := ⟨bD0, hb1', hb2'⟩
      have hval : rt.rootDBlocks D s.1.2 bD.1 =
          rt.constBlock D bD.1 (l (Sum.inr ⟨a, haL⟩)) := by
        apply rt.rootDBlocks_eq_const_of_fullMap bD.1 s.1 (l (Sum.inr ⟨a, haL⟩))
        rw [show bD.1.1 = b from rfl]
        exact hcoll.symm.trans (rt.phaseCoords_inr_eq_fullMap hω (r := ⟨a, haR⟩) haL).symm
      exact rt.mem_oldDataCollisionEvent_of_newRootL r1 r2
        (rt.mem_newRootLCollisionEventExcl_of_atom bD (Sum.inr ⟨a, haL⟩) hω hval)
    · have hbL : b ∈ rt.Rset (rt.I \ D) := by
        have h := rt.Rset_union_sdiff D
        have hb : b ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by rwa [h]
        exact (Finset.mem_union.mp hb).resolve_left hbD
      have hcoord := rt.mem_phaseFiber.mp hω
      have hpc : rt.phaseCoords D hDI s.1 (Sum.inr ⟨a, haL⟩) =
          rt.phaseCoords D hDI s.1 (Sum.inr ⟨b, hbL⟩) := by
        rw [hcoord, rt.phaseCoords_inr_eq_fullMap hω (r := ⟨a, haR⟩) haL,
          rt.phaseCoords_inr_eq_fullMap hω (r := ⟨b, hbR⟩) hbL]
        exact hcoll
      have heq := hphaseInj hpc
      injection heq with hsub
      exact (hne (congrArg Subtype.val hsub)).elim

set_option maxHeartbeats 2000000 in
theorem nonInjective_mem_oldDataCollision_or_selected {D : Finset V}
    {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (r1 r2 : ↥(rt.Rset D))
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (s : rt.ExtSample U Uset yI)
    (hω : s.1 ∈ rt.phaseFiber D hDI l)
    (hphaseInj : Function.Injective (rt.phaseCoords D hDI s.1))
    (hlocal : ∀ J : ↥(rt.components D),
      rt.IsLocalEmbedding B (rt.localX J.2 s.1) (rt.localW J.1 s.1)
        (rt.localB J.1 s.1))
    (hnonInj : ¬ Function.Injective (rt.fullMap s.1)) :
    s.1 ∈ rt.oldDataCollisionEvent hDI r1 r2 l ∨
      s ∈ rt.selectedRootCollisionEvent r1 r2 Uset yI := by
  classical
  have hpair : ∃ u v : V, rt.fullMap s.1 u = rt.fullMap s.1 v ∧ u ≠ v := by
    by_contra h
    apply hnonInj
    intro u v huv
    by_contra huvne
    exact h ⟨u, v, huv, huvne⟩
  obtain ⟨u, v, hcoll, huv⟩ := hpair
  by_cases hsel : u = r1.1 ∨ u = r2.1 ∨ v = r1.1 ∨ v = r2.1
  · right
    exact rt.mem_selectedRootCollisionEvent_of_collision r1 r2 Uset yI s huv hcoll hsel
  · left
    simp only [not_or] at hsel
    obtain ⟨hu1, hu2, hv1, hv2⟩ := hsel
    by_cases huI : u ∈ rt.I
    · by_cases hvI : v ∈ rt.I
      · by_cases huD : u ∈ D
        · by_cases hvD : v ∈ D
          · have hcoord := rt.mem_phaseFiber.mp hω
            have hpc : rt.phaseCoords D hDI s.1 (Sum.inl ⟨u, huD⟩) =
                rt.phaseCoords D hDI s.1 (Sum.inl ⟨v, hvD⟩) := by
              rw [hcoord, rt.phaseCoords_inl_eq_fullMap hω huD,
                rt.phaseCoords_inl_eq_fullMap hω hvD]
              exact hcoll
            have heq := hphaseInj hpc
            injection heq with hsub
            exact (huv (congrArg Subtype.val hsub)).elim
          · have hvID : v ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨hvI, hvD⟩
            obtain ⟨J, hJ, hvJ⟩ := rt.exists_component_mem hvID
            let Jc : ↥(rt.components D) := ⟨J, hJ⟩
            have hlocval : rt.localX Jc.2 s.1 ⟨v, hvJ⟩ =
                l (Sum.inl ⟨u, huD⟩) := by
              rw [rt.localX_eq_fullMap J hJ s.1 v hvJ, ← hcoll]
              exact (rt.phaseCoords_inl_eq_fullMap hω huD).symm
            exact rt.mem_oldDataCollisionEvent_of_oldL r1 r2
              (rt.mem_oldLCollisionEvent_of_atom Jc hvJ (Sum.inl ⟨u, huD⟩)
                hω hlocval)
        · have huID : u ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨huI, huD⟩
          obtain ⟨J, hJ, huJ⟩ := rt.exists_component_mem huID
          let Jc : ↥(rt.components D) := ⟨J, hJ⟩
          by_cases hvD : v ∈ D
          · have hlocval : rt.localX Jc.2 s.1 ⟨u, huJ⟩ =
                l (Sum.inl ⟨v, hvD⟩) := by
              rw [rt.localX_eq_fullMap J hJ s.1 u huJ, hcoll]
              exact (rt.phaseCoords_inl_eq_fullMap hω hvD).symm
            exact rt.mem_oldDataCollisionEvent_of_oldL r1 r2
              (rt.mem_oldLCollisionEvent_of_atom Jc huJ (Sum.inl ⟨v, hvD⟩)
                hω hlocval)
          · have hvID : v ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨hvI, hvD⟩
            obtain ⟨J', hJ', hvJ'⟩ := rt.exists_component_mem hvID
            by_cases hJJ : J = J'
            · have hvJ : v ∈ J := by
                rw [hJJ]
                exact hvJ'
              have hsub : (⟨u, huJ⟩ : ↥J) = ⟨v, hvJ⟩ := by
                apply (hlocal Jc).injective
                rw [rt.localX_eq_fullMap J hJ s.1 u huJ,
                  rt.localX_eq_fullMap J hJ s.1 v hvJ]
                exact hcoll
              exact (huv (congrArg Subtype.val hsub)).elim
            · let Jc' : ↥(rt.components D) := ⟨J', hJ'⟩
              have hJJc : Jc ≠ Jc' := by
                intro h
                exact hJJ (congrArg Subtype.val h)
              exact rt.mem_oldDataCollisionEvent_of_oldCollision r1 r2
                (rt.mem_oldCollisionEvent_of_pair Jc Jc' hJJc huJ hvJ' hω hcoll)
      · have hvR : v ∈ rt.R := by
          by_contra h
          exact hvI ((rt.mem_I).mpr h)
        exact rt.mem_oldDataCollisionEvent_of_inner_root r1 r2 s hω hphaseInj
          huI hvR hv1 hv2 hcoll
    · have huR : u ∈ rt.R := by
        by_contra h
        exact huI ((rt.mem_I).mpr h)
      by_cases hvI : v ∈ rt.I
      · exact rt.mem_oldDataCollisionEvent_of_inner_root r1 r2 s hω hphaseInj
          hvI huR hu1 hu2 hcoll.symm
      · have hvR : v ∈ rt.R := by
          by_contra h
          exact hvI ((rt.mem_I).mpr h)
        exact rt.mem_oldDataCollisionEvent_of_root_root r1 r2 s hω hphaseInj
          huR hvR hu1 hu2 hv1 hv2 huv hcoll

set_option maxHeartbeats 3000000 in
theorem extendedAcceptedMass_nonEmbedding_le_collision_fiber {D : Finset V}
    {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    {ε : ℝ}
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l
        (rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
          rt.nonEmbeddingEvent B Uset yI ∩
          rt.liftedFiber D hDI Uset yI l) ≤
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l
        (rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
          rt.collisionEvent (D := D) hDI r1 r2 Uset yI l ∩
          rt.liftedFiber D hDI Uset yI l) := by
  classical
  let A : Finset (rt.ExtSample U Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let N := rt.nonEmbeddingEvent B Uset yI
  let C := rt.collisionEvent (D := D) hDI r1 r2 Uset yI l
  let F := rt.liftedFiber D hDI Uset yI l
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  change rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn l (A ∩ N ∩ F) ≤
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn l (A ∩ C ∩ F)
  delta extendedAcceptedMass
  refine LeafCondition.sum_le_sum_of_forall_ne_zero_mem
    (S := A ∩ N ∩ F) (T := A ∩ C ∩ F) ?_ ?_
  · intro s
    exact mul_nonneg
      (FinProb.mass_nonneg (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn) s)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l s.1)
  · intro s hsS hwne
    have hweight_nonneg : 0 ≤
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).mass s * rt.acceptanceProduct B hpos D hDI K h l s.1 :=
      mul_nonneg
        (FinProb.mass_nonneg (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn) s)
        (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l s.1)
    have hweight_pos : 0 <
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).mass s * rt.acceptanceProduct B hpos D hDI K h l s.1 :=
      lt_of_le_of_ne hweight_nonneg (Ne.symm hwne)
    obtain ⟨hmass, hacc⟩ := LeafCondition.pos_of_mul_pos hweight_pos
      (FinProb.mass_nonneg (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn) s)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l s.1)
    rw [Finset.mem_inter] at hsS
    obtain ⟨hsAN, hsF⟩ := hsS
    rw [Finset.mem_inter] at hsAN
    obtain ⟨hsA, hsN⟩ := hsAN
    obtain ⟨hsG, hsComp⟩ := Finset.mem_inter.mp hsA
    obtain ⟨hs_phase, _⟩ :=
      (rt.mem_liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
        h τ ε).mp hsG
    have hphaseInj : Function.Injective (rt.phaseCoords D hDI s.1) := by
      have hpred := (Finset.mem_filter.mp hs_phase).2
      exact hpred.1
    have hcoord : rt.phaseCoords D hDI s.1 = l := (rt.mem_liftedFiber).mp hsF
    have hω : s.1 ∈ rt.phaseFiber D hDI l := (rt.mem_phaseFiber).mpr hcoord
    have hclass :=
      rt.extendedLaw_classHom_of_comparison (D := D) (hDI := hDI)
        (Uset := Uset) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12
        hn huy hr1 hr2 l s (ε := ε) hmass hsComp hacc hω
    have hsNotEmb : ¬ rt.IsGlobalEmbedding B s.1 :=
      (rt.mem_nonEmbeddingEvent B).mp (by simpa [N] using hsN)
    have hnonInj : ¬ Function.Injective (rt.fullMap s.1) := by
      intro hinj
      exact hsNotEmb ⟨hclass, hinj⟩
    have hlocal : ∀ J : ↥(rt.components D),
        rt.IsLocalEmbedding B (rt.localX J.2 s.1) (rt.localW J.1 s.1)
          (rt.localB J.1 s.1) := by
      intro J
      exact rt.acceptanceProduct_pos_localEmbedding (D := D) (hDI := hDI)
        B hpos K h hsupp l s.1 hω J hacc
    have hcoll := rt.nonInjective_mem_oldDataCollision_or_selected B r1 r2
      s hω hphaseInj hlocal hnonInj
    have hmemC : s ∈ C :=
      rt.mem_collisionEvent_of_old_or_selected r1 r2 s hcoll
    rw [Finset.mem_inter]
    refine ⟨?_, hsF⟩
    rw [Finset.mem_inter]
    exact ⟨hsA, hmemC⟩

lemma acceptedMass_nonneg {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (S : Finset (rt.Sample U)) :
    0 ≤ rt.acceptedMass B hpos hE D hDI K h l S := by
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  delta acceptedMass
  exact Finset.sum_nonneg
    (fun ω _ => mul_nonneg
      (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω))

lemma acceptedMass_eq_sum {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (S : Finset (rt.Sample U)) :
    rt.acceptedMass B hpos hE D hDI K h l S =
      ∑ ω ∈ S, (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω := rfl

lemma acceptedMass_le_innerPhaseLaw_prob {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤
      (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  rw [rt.acceptedMass_eq_sum]
  have hprob_eq : (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) =
      ∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω := rfl
  rw [hprob_eq]
  apply Finset.sum_le_sum
  intro ω _
  have hle1 : rt.acceptanceProduct B hpos D hDI K h l ω ≤ 1 :=
    rt.acceptanceProduct_le_one B hpos K h hsupp l ω
  calc (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω
      ≤ (rt.innerPhaseLaw B hpos hE D K).mass ω * 1 :=
        mul_le_mul_of_nonneg_left hle1
          (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
    _ = (rt.innerPhaseLaw B hpos hE D K).mass ω := by ring

lemma exists_phaseFiber_weight_pos {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    ∃ ω ∈ rt.phaseFiber D hDI l,
      0 < (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  by_contra hnot
  push_neg at hnot
  have hzero : (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω) = 0 := by
    apply Finset.sum_eq_zero
    intro ω hω
    have hle := hnot ω hω
    have hnn := mul_nonneg
      (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
    exact le_antisymm hle hnn
  rw [rt.acceptedMass_eq_sum] at hAcc
  rw [hzero] at hAcc
  exact lt_irrefl _ hAcc

lemma exists_innerFiber_of_acceptedMass_pos {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    ∃ x0 : ↥rt.I → U, x0 ∈ rt.innerFiber D hDI l := by
  classical
  by_contra h
  have hempty : rt.phaseFiber D hDI l = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨ω, hω⟩ := hne
    have hωprod : ω ∈ rt.innerFiber D hDI l ×ˢ rt.rootFiber D hDI l := by
      rwa [rt.phaseFiber_eq_product] at hω
    exact h ⟨ω.1, (Finset.mem_product.mp hωprod).1⟩
  rw [rt.acceptedMass_eq_sum, hempty] at hAcc
  simpa using hAcc

lemma phaseFactorD_nonneg {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    0 ≤ rt.phaseFactorD B hpos D K x w := by
  classical
  delta phaseFactorD
  apply mul_nonneg
  · exact div_nonneg (rt.innerMassD_nonneg B hpos D x) (Nat.cast_nonneg _)
  · apply Finset.prod_nonneg
    intro r _
    exact FinProb.mass_nonneg (rt.blockDist B hpos D K x (Sum.inr r)) _

lemma phaseLocalJ_nonneg {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (J : ↥(rt.components D)) (x : ↥rt.I → U) (w : ↥rt.R → U) :
    0 ≤ rt.phaseLocalJ B hpos D K J x w := by
  delta phaseLocalJ
  exact mul_nonneg (rt.innerMassJ_nonneg B hpos J.1 x)
    (FinProb.mass_nonneg (rt.blockDist B hpos D K x (Sum.inl J)) _)

lemma phaseLocalJ_pos_of_phaseMass_pos {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U)
    (hmass : 0 < (rt.innerPhaseLaw B hpos hE D K).mass (x, w))
    (J : ↥(rt.components D)) :
    0 < rt.phaseLocalJ B hpos D K J x w := by
  classical
  rw [rt.phaseMass_factor B hpos hE D K hDI x w] at hmass
  have hDnonneg : 0 ≤ rt.phaseFactorD B hpos D K x w :=
    rt.phaseFactorD_nonneg (D := D) (hDI := hDI) B hpos K x w
  have hJnonneg : ∀ J : ↥(rt.components D),
      0 ≤ rt.phaseLocalJ B hpos D K J x w :=
    fun J => rt.phaseLocalJ_nonneg (D := D) (hDI := hDI) B hpos K J x w
  have hprod_nonneg : 0 ≤ ∏ J : ↥(rt.components D),
      rt.phaseLocalJ B hpos D K J x w :=
    Finset.prod_nonneg (fun J _ => hJnonneg J)
  have hboth := LeafCondition.pos_of_mul_pos hmass hDnonneg hprod_nonneg
  have hprod_pos := hboth.2
  have hne := (Finset.prod_ne_zero_iff.mp (ne_of_gt hprod_pos)) J
    (Finset.mem_univ J)
  exact lt_of_le_of_ne (hJnonneg J) (Ne.symm hne)

lemma localPhaseWeight_pos_of_phaseMass_pos {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {x : ↥rt.I → U} {w : ↥rt.R → U}
    (hx : x ∈ rt.innerFiber D hDI l) (hw : w ∈ rt.rootFiber D hDI l)
    (hmass : 0 < (rt.innerPhaseLaw B hpos hE D K).mass (x, w))
    (J : ↥(rt.components D)) :
    0 < rt.localPhaseWeight B hpos D hDI K l J
      ((rt.innerFunEquiv (U := U) D hDI x).2 J) := by
  have h := rt.phaseLocalJ_eq_localPhaseWeight B hpos D hDI K l J w hw x hx
  rw [← h]
  exact rt.phaseLocalJ_pos_of_phaseMass_pos (D := D) (hDI := hDI) B hpos hE K x w hmass J

set_option maxHeartbeats 1000000 in
lemma localTotal_pos_of_acceptedMass_pos {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l))
    (J : ↥(rt.components D)) :
    0 < rt.localTotal B hpos D hDI K h l J := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  obtain ⟨ω, hω, hprodpos⟩ :=
    rt.exists_phaseFiber_weight_pos B hpos hE K h δ τ c0 hphase l hAcc
  have hprod := LeafCondition.pos_of_mul_pos hprodpos
    (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
    (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hmass : 0 < (rt.innerPhaseLaw B hpos hE D K).mass ω := hprod.1
  have haccω : 0 < rt.acceptanceProduct B hpos D hDI K h l ω := hprod.2
  have hωprod : ω ∈ rt.innerFiber D hDI l ×ˢ rt.rootFiber D hDI l := by
    rwa [rt.phaseFiber_eq_product] at hω
  obtain ⟨hx, hw⟩ := Finset.mem_product.mp hωprod
  let zJ := (rt.innerFunEquiv (U := U) D hDI ω.1).2 J
  have hweightpos : 0 < rt.localPhaseWeight B hpos D hDI K l J zJ :=
    rt.localPhaseWeight_pos_of_phaseMass_pos B hpos hE K hx hw hmass J
  have htestpos : 0 < rt.localTest h D hDI l J zJ :=
    rt.localTest_pos_of_acceptanceProduct_pos B hpos K h hsupp l ω J haccω
  delta localTotal
  apply Finset.sum_pos'
  · intro z _
    exact mul_nonneg (rt.localPhaseWeight_nonneg B hpos D hDI K l J z)
      (rt.localTest_nonneg B h hsupp l J z)
  · exact ⟨zJ, Finset.mem_univ _, mul_pos hweightpos htestpos⟩

set_option maxHeartbeats 1000000 in
lemma localAtom_le_of_mem_phaseEventImage {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (ε : ℝ)
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (hL : l ∈ (rt.phaseEvent B hpos hE D hDI K h τ ∩
        rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image
        (rt.phaseCoords D hDI))
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l))
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U) :
    rt.localAtom B hpos D hDI K h l J v a ≤
      (δ / τ) * rt.localTotal B hpos D hDI K h l J := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  obtain ⟨ω, hω, hprodpos⟩ :=
    rt.exists_phaseFiber_weight_pos B hpos hE K h δ τ c0 hphase l hAcc
  have hprod := LeafCondition.pos_of_mul_pos hprodpos
    (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
    (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hmassω : 0 < (rt.innerPhaseLaw B hpos hE D K).mass ω := hprod.1
  let wJ := rt.lRootJ D hDI l J
  let xB := rt.lLocalB D hDI l J
  have hl : l ∈ rt.localCoords D hDI J wJ xB := by
    change l ∈ (Finset.univ : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).filter
      (fun l => rt.lRootJ D hDI l J = wJ ∧ rt.lLocalB D hDI l J = xB)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  have hmemLocal : ω ∈ rt.localEvent J.2 wJ xB := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rt.localW_of_phaseFiber hω J,
        rt.localB_of_phaseFiber hω J⟩
  have hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent J.2 wJ xB) := by
    have hprob_eq : (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent J.2 wJ xB) =
        ∑ η ∈ rt.localEvent J.2 wJ xB,
          (rt.innerPhaseLaw B hpos hE D K).mass η := rfl
    rw [hprob_eq]
    exact Finset.sum_pos'
      (fun η _ => FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) η)
      ⟨ω, hmemLocal, hmassω⟩
  obtain ⟨η, hη, hPaη⟩ := Finset.mem_image.mp hL
  have hηPhase : η ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
    (Finset.mem_inter.mp hη).1
  have hpred := (Finset.mem_filter.mp hηPhase).2
  have hωη : η ∈ rt.phaseFiber D hDI l := (rt.mem_phaseFiber).mpr hPaη
  have hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J.1) J.2 wJ xB := by
    have hmeanη := hpred.2 J.1 J.2
    rwa [rt.localW_of_phaseFiber hωη J, rt.localB_of_phaseFiber hωη J] at hmeanη
  have hatom := rt.localAtom_weight_le B hpos hE D hDI K h δ τ c0 hphase
    J.2 wJ xB l hl hprob hmean v a
  change (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ *
        (rt.localTest h D hDI l J zJ *
          (if zJ v = a then 1 else 0))) ≤
    (δ / τ) * (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ *
        rt.localTest h D hDI l J zJ)
  exact hatom

set_option maxHeartbeats 2000000 in
lemma acceptedMass_oldDataCollision_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (r1 r2 : ↥(rt.Rset D))
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l))
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < rt.localTotal B hpos D hDI K h l J)
    (hAtom : ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hx0 : ∃ x0 : ↥rt.I → U, x0 ∈ rt.innerFiber D hDI l) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.oldDataCollisionEvent hDI r1 r2 l) ≤
      ((Fintype.card (rt.PairIndex D) : ℝ) +
          (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) +
        ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
          ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
          (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
          (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  have hδτ_nonneg : 0 ≤ δ / τ := div_nonneg hphase.2.2.1 (le_of_lt hphase.1)
  obtain ⟨x0, hx0⟩ := hx0
  let A : ℝ := rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
  let C1 : ℝ := (Fintype.card (rt.PairIndex D) : ℝ)
  let C2 : ℝ := (Fintype.card (rt.OldLIndex D) : ℝ)
  let C3 : ℝ := (Fintype.card (rt.NewRootLIndex D) : ℝ)
  let C4 : ℝ := ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ)
  let C5 : ℝ := (Fintype.card (rt.NewRootPairIndex D) : ℝ)
  let E1 := rt.oldCollisionEvent D hDI l
  let E2 := rt.oldLCollisionEvent D hDI l
  let E3 := rt.newRootLCollisionEventExcl D hDI r1 r2 l
  let E4 := rt.newRootOldCollisionEventExcl D hDI r1 r2 l
  let E5 := rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l
  have hE1 : rt.acceptedMass B hpos hE D hDI K h l E1 ≤
      C1 * (δ / τ) * A := by
    exact rt.oldCollision_acceptMass_le B hpos hE D hDI K h hsupp δ τ l
      hF hTpos hAtom hAcc hδτ_nonneg
  have hE2 : rt.acceptedMass B hpos hE D hDI K h l E2 ≤
      C2 * (δ / τ) * A := by
    exact rt.oldLCollision_acceptMass_le B hpos hE D hDI K h hsupp δ τ l
      hF hTpos hAtom hAcc
  have hE3 : rt.acceptedMass B hpos hE D hDI K h l E3 ≤
      C3 * (κ / B.avgDegree) * A := by
    exact rt.newRootLCollisionEventExcl_acceptMass_le (D := D) (hDI := hDI)
      B hpos hE K h hsupp r1 r2 l x0 hx0 hNr hn hAcc
  have hE4 : rt.acceptedMass B hpos hE D hDI K h l E4 ≤
      C4 * (κ / B.avgDegree) * A := by
    simpa only [C4, A] using
      rt.newRootOldCollisionEventExcl_acceptMass_le_tree (D := D) (hDI := hDI)
        B hpos hE K h hsupp r1 r2 l x0 hx0 hNr hn
  have hE5 : rt.acceptedMass B hpos hE D hDI K h l E5 ≤
      C5 * (κ / B.avgDegree) * A := by
    exact rt.newRootNewRootCollisionEventExcl_acceptMass_le (D := D)
      (hDI := hDI) B hpos hE K h hsupp r1 r2 l x0 hx0 hNr hn
  have h1 := rt.acceptedMass_union_le (hDI := hDI) B hpos hE K h hsupp l E1 E2
  have h2 := rt.acceptedMass_union_le (hDI := hDI) B hpos hE K h hsupp l
    (E1 ∪ E2) E3
  have h3 := rt.acceptedMass_union_le (hDI := hDI) B hpos hE K h hsupp l
    ((E1 ∪ E2) ∪ E3) E4
  have h4 := rt.acceptedMass_union_le (hDI := hDI) B hpos hE K h hsupp l
    (((E1 ∪ E2) ∪ E3) ∪ E4) E5
  have hsum : rt.acceptedMass B hpos hE D hDI K h l
      ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5) ≤
      rt.acceptedMass B hpos hE D hDI K h l E1 +
        rt.acceptedMass B hpos hE D hDI K h l E2 +
        rt.acceptedMass B hpos hE D hDI K h l E3 +
        rt.acceptedMass B hpos hE D hDI K h l E4 +
        rt.acceptedMass B hpos hE D hDI K h l E5 := by
    linarith
  change rt.acceptedMass B hpos hE D hDI K h l
      (rt.oldDataCollisionEvent hDI r1 r2 l) ≤
    (C1 + C2) * (δ / τ) * A +
      (C3 + C4 + C5) * (κ / B.avgDegree) * A
  rw [rt.oldDataCollisionEvent_eq r1 r2 l]
  calc
    rt.acceptedMass B hpos hE D hDI K h l
        ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5)
        ≤ rt.acceptedMass B hpos hE D hDI K h l E1 +
            rt.acceptedMass B hpos hE D hDI K h l E2 +
            rt.acceptedMass B hpos hE D hDI K h l E3 +
            rt.acceptedMass B hpos hE D hDI K h l E4 +
            rt.acceptedMass B hpos hE D hDI K h l E5 := hsum
    _ ≤ C1 * (δ / τ) * A + C2 * (δ / τ) * A +
          C3 * (κ / B.avgDegree) * A + C4 * (κ / B.avgDegree) * A +
          C5 * (κ / B.avgDegree) * A := by
        linarith
    _ = (C1 + C2) * (δ / τ) * A + (C3 + C4 + C5) * (κ / B.avgDegree) * A := by
        ring

set_option maxHeartbeats 1000000 in
lemma sum_acceptedMass_phaseFiber_le_one {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)) :
    (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l)) ≤ 1 := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  let P := rt.innerPhaseLaw B hpos hE D K
  let idx := (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
  let T : idx → Finset (rt.Sample U) := fun l => rt.phaseFiber D hDI l
  have hle_univ : (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l)) ≤
      ∑ l : idx, rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
    intro l _ _
    exact rt.acceptedMass_nonneg B hpos hE K h δ τ c0 hphase l
      (rt.phaseFiber D hDI l)
  have hterm : ∀ l : idx, rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l) ≤
      ∑ ω ∈ rt.phaseFiber D hDI l, P.mass ω := by
    intro l
    delta acceptedMass
    apply Finset.sum_le_sum
    intro ω _
    have hle1 : rt.acceptanceProduct B hpos D hDI K h l ω ≤ 1 :=
      rt.acceptanceProduct_le_one B hpos K h hsupp l ω
    calc P.mass ω * rt.acceptanceProduct B hpos D hDI K h l ω
        ≤ P.mass ω * 1 :=
          mul_le_mul_of_nonneg_left hle1 (FinProb.mass_nonneg P ω)
      _ = P.mass ω := by ring
  have hdisj : (↑(Finset.univ : Finset idx) : Set idx).PairwiseDisjoint T := by
    intro l _ l' _ hne
    exact rt.phaseFiber_disjoint hne
  have hbiUnion : (Finset.univ : Finset idx).biUnion T = Finset.univ := by
    ext ω
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      refine Finset.mem_biUnion.mpr ⟨rt.phaseCoords D hDI ω, Finset.mem_univ _, ?_⟩
      exact (rt.mem_phaseFiber).mpr rfl
  have hsum_all : (∑ l : idx, ∑ ω ∈ T l, P.mass ω) = ∑ ω : rt.Sample U, P.mass ω := by
    rw [← Finset.sum_biUnion hdisj]
    rw [hbiUnion]
  calc
    (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l))
        ≤ ∑ l : idx, rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) :=
          hle_univ
    _ ≤ ∑ l : idx, ∑ ω ∈ T l, P.mass ω :=
          Finset.sum_le_sum (fun l _ => hterm l)
    _ = ∑ ω : rt.Sample U, P.mass ω := hsum_all
    _ = 1 := FinProb.sum_mass P

lemma extendedAcceptedMass_mono {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {S T : Finset (rt.ExtSample U Uset yI)} (hST : S ⊆ T) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l S ≤
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l T := by
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  delta extendedAcceptedMass
  apply Finset.sum_le_sum_of_subset_of_nonneg hST
  intro s _ _
  exact mul_nonneg
    (FinProb.mass_nonneg (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn) s)
    (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l s.1)

set_option maxHeartbeats 1000000 in
lemma liftedAcceptedMass_mono {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    {S T : Finset (rt.ExtSample U Uset yI)} (hST : S ⊆ T) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L S ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L T := by
  delta liftedAcceptedMass
  apply Finset.sum_le_sum
  intro l _
  apply rt.extendedAcceptedMass_mono B hpos hE K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn l
  intro s hs
  rw [Finset.mem_inter] at hs ⊢
  exact ⟨hST hs.1, hs.2⟩

set_option maxHeartbeats 1000000 in
lemma liftedAcceptedMass_union_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (S T : Finset (rt.ExtSample U Uset yI)) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L (S ∪ T) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn L S +
        rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn L T := by
  delta liftedAcceptedMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rw [Finset.union_inter_distrib_right]
  exact rt.extendedAcceptedMass_union_le (D := D) (hDI := hDI) B hpos hE K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 hn l
    (S ∩ rt.liftedFiber D hDI Uset yI l)
    (T ∩ rt.liftedFiber D hDI Uset yI l)

set_option maxHeartbeats 2000000 in
lemma liftedAcceptedMass_nonEmbedding_le_collision_sum {D : Finset V}
    {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    {ε : ℝ}
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ∩
          rt.nonEmbeddingEvent B Uset yI) ≤
      ∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn l
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ∩
          rt.collisionEvent (D := D) hDI r1 r2 Uset yI l ∩
          rt.liftedFiber D hDI Uset yI l) := by
  delta liftedAcceptedMass
  apply Finset.sum_le_sum
  intro l _
  exact rt.extendedAcceptedMass_nonEmbedding_le_collision_fiber (D := D)
    (hDI := hDI) (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0 hphase hU
    uI yI huU hyB r1 r2 h12 hn huy hr1 hr2 (ε := ε) l

set_option maxHeartbeats 2000000 in
lemma liftedAcceptedMass_selectedRootCollision_le {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI) (ε : ℝ)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)) :
    (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
        uI yI huU hyB r1 r2 hn l
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
            rt.selectedRootCollisionEvent r1 r2 Uset yI) ∩
          rt.liftedFiber D hDI Uset yI l)) ≤
      (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) := by
  classical
  let A : Finset (rt.ExtSample U Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let Sel : Finset (rt.ExtSample U Uset yI) :=
    rt.selectedRootCollisionEvent r1 r2 Uset yI
  have hsum : (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn l ((A ∩ Sel) ∩
          rt.liftedFiber D hDI Uset yI l)) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L
        (rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩ Sel) := by
    delta liftedAcceptedMass
    apply Finset.sum_le_sum
    intro l _
    apply rt.extendedAcceptedMass_mono B hpos hE K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn l
    intro s hs
    rw [Finset.mem_inter] at hs ⊢
    obtain ⟨hsF, hsFiber⟩ := hs
    -- `hsF : s ∈ A ∩ Sel`
    rw [Finset.mem_inter] at hsF
    obtain ⟨hsA, hsSel⟩ := hsF
    rw [Finset.mem_inter] at hsA
    obtain ⟨_, hsComp⟩ := hsA
    rw [Finset.mem_inter]
    exact ⟨⟨hsComp, hsSel⟩, hsFiber⟩
  have hprob : rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h
        δ τ c0 hphase hU uI yI huU hyB r1 r2 hn L
        (rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩ Sel) ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩ Sel) :=
    rt.liftedAcceptedMass_le_prob (D := D) (hDI := hDI) B hpos hE K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn L _
  have hbound := rt.extendedLaw_prob_comparison_selectedRootCollision_le
    (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 h12 hn rdata0 ε
  exact le_trans (le_trans hsum hprob) hbound

set_option maxHeartbeats 3000000 in
lemma liftedAcceptedMass_oldDataCollision_le {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {κ : ℝ} (hNr : B.IsNearRegular κ)
    (rdata0 : rt.ResampleData U Uset yI) (ε : ℝ)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (hF : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∀ J : ↥(rt.components D),
          0 < rt.localTotal B hpos D hDI K h l J)
    (hAtom : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
          rt.localAtom B hpos D hDI K h l J v a ≤
            (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hx0 : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∃ x0 : ↥rt.I → U, x0 ∈ rt.innerFiber D hDI l) :
    (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
        uI yI huU hyB r1 r2 hn l
        (((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ∩
            rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI) ∩
          rt.liftedFiber D hDI Uset yI l)) ≤
      (((Fintype.card (rt.PairIndex D) : ℝ) +
          (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
        ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
          ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
          (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
          (κ / B.avgDegree)) *
        (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l)) := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  let A : Finset (rt.ExtSample U Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let C_old : ℝ :=
    ((Fintype.card (rt.PairIndex D) : ℝ) +
        (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
      ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
        ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
        (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
        (κ / B.avgDegree)
  change (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn l
      ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI) ∩
        rt.liftedFiber D hDI Uset yI l)) ≤
    C_old * (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l))
  have hper : ∀ l ∈ L,
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn l
          ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI) ∩
            rt.liftedFiber D hDI Uset yI l) ≤
        C_old * rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l) := by
    intro l hl
    let E := rt.oldDataCollisionEvent hDI r1 r2 l
    let F := rt.liftedFiber D hDI Uset yI l
    have h1 : rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn l
          ((A ∩ rt.oldEventLift E Uset yI) ∩ F) ≤
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l (rt.oldEventLift E Uset yI ∩ F) := by
      apply rt.extendedAcceptedMass_mono B hpos hE K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn l
      intro s hs
      rw [Finset.mem_inter] at hs ⊢
      obtain ⟨hsA, hsF⟩ := hs
      rw [Finset.mem_inter] at hsA
      exact ⟨hsA.2, hsF⟩
    have h2 : rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn l (rt.oldEventLift E Uset yI ∩ F) =
        rt.acceptedMass B hpos hE D hDI K h l (E ∩ rt.phaseFiber D hDI l) := by
      have h := rt.oldDataCollisionEvent_extendedAcceptedMass_eq (D := D)
        (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12
        hn l rdata0
      simpa only [Finset.inter_comm] using h
    have hbase : rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn l
          ((A ∩ rt.oldEventLift E Uset yI) ∩ F) ≤
        rt.acceptedMass B hpos hE D hDI K h l (E ∩ rt.phaseFiber D hDI l) :=
      le_trans h1 (le_of_eq h2)
    by_cases hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l)
    · have h3 : rt.acceptedMass B hpos hE D hDI K h l
            (E ∩ rt.phaseFiber D hDI l) ≤
          rt.acceptedMass B hpos hE D hDI K h l E :=
        rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
          (Finset.inter_subset_left)
      have hbound := rt.acceptedMass_oldDataCollision_le (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase r1 r2 hNr hn l hAcc
        (hF l hl hAcc) (hTpos l hl hAcc) (hAtom l hl hAcc) (hx0 l hl hAcc)
      have hbound' : rt.acceptedMass B hpos hE D hDI K h l E ≤
          C_old * rt.acceptedMass B hpos hE D hDI K h l
            (rt.phaseFiber D hDI l) := by
        calc
          rt.acceptedMass B hpos hE D hDI K h l E
              ≤ ((Fintype.card (rt.PairIndex D) : ℝ) +
                    (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) *
                    rt.acceptedMass B hpos hE D hDI K h l
                      (rt.phaseFiber D hDI l) +
                  ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
                    ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
                    (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
                    (κ / B.avgDegree) *
                    rt.acceptedMass B hpos hE D hDI K h l
                      (rt.phaseFiber D hDI l) := hbound
          _ = C_old * rt.acceptedMass B hpos hE D hDI K h l
                (rt.phaseFiber D hDI l) := by
              dsimp only [C_old]
              ring
      exact le_trans (le_trans hbase h3) hbound'
    · have hzero : rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l) = 0 :=
        le_antisymm (le_of_not_gt hAcc)
          (rt.acceptedMass_nonneg B hpos hE K h δ τ c0 hphase l
            (rt.phaseFiber D hDI l))
      have hle0 : rt.acceptedMass B hpos hE D hDI K h l
          (E ∩ rt.phaseFiber D hDI l) ≤ 0 := by
        rw [← hzero]
        exact rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
          (Finset.inter_subset_right)
      have hles : rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn l
          ((A ∩ rt.oldEventLift E Uset yI) ∩ F) ≤ 0 :=
        le_trans hbase hle0
      rw [hzero, mul_zero]
      exact hles
  calc
    (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
        uI yI huU hyB r1 r2 hn l
        ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI) ∩
          rt.liftedFiber D hDI Uset yI l))
        ≤ ∑ l ∈ L, C_old * rt.acceptedMass B hpos hE D hDI K h l
            (rt.phaseFiber D hDI l) :=
          Finset.sum_le_sum (fun l hl => hper l hl)
    _ = C_old * (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l)) := by
        rw [Finset.mul_sum]

set_option maxHeartbeats 3000000 in
theorem liftedAcceptedMass_nonEmbedding_le_bound {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    {κ : ℝ} (hNr : B.IsNearRegular κ)
    (rdata0 : rt.ResampleData U Uset yI) (ε : ℝ)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (hF : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∀ J : ↥(rt.components D),
          0 < rt.localTotal B hpos D hDI K h l J)
    (hAtom : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
          rt.localAtom B hpos D hDI K h l J v a ≤
            (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hx0 : ∀ l ∈ L,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∃ x0 : ↥rt.I → U, x0 ∈ rt.innerFiber D hDI l) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ∩
          rt.nonEmbeddingEvent B Uset yI) ≤
      (((Fintype.card (rt.PairIndex D) : ℝ) +
          (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
        ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
          ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
          (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
          (κ / B.avgDegree)) *
        (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l)) +
      (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) := by
  classical
  let A : Finset (rt.ExtSample U Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let Sel : Finset (rt.ExtSample U Uset yI) :=
    rt.selectedRootCollisionEvent r1 r2 Uset yI
  let C_old : ℝ :=
    ((Fintype.card (rt.PairIndex D) : ℝ) +
        (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
      ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
        ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
        (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
        (κ / B.avgDegree)
  change rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn L
      (A ∩ rt.nonEmbeddingEvent B Uset yI) ≤
    C_old * (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l)) +
      (2 * (Fintype.card V : ℝ) + 1) * (δ / τ)
  have hroute := rt.liftedAcceptedMass_nonEmbedding_le_collision_sum (D := D)
    (hDI := hDI) (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0 hphase hU
    uI yI huU hyB r1 r2 h12 hn huy hr1 hr2 (ε := ε) L
  have hsplit_l : ∀ l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U,
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l
          ((A ∩ rt.collisionEvent (D := D) hDI r1 r2 Uset yI l) ∩
            rt.liftedFiber D hDI Uset yI l) ≤
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn l
            ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l)
                Uset yI) ∩ rt.liftedFiber D hDI Uset yI l) +
          rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn l
            ((A ∩ Sel) ∩ rt.liftedFiber D hDI Uset yI l) := by
    intro l
    have hsubset :
        (A ∩ rt.collisionEvent (D := D) hDI r1 r2 Uset yI l) ∩
            rt.liftedFiber D hDI Uset yI l ⊆
          (((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l)
                Uset yI) ∪ (A ∩ Sel)) ∩
            rt.liftedFiber D hDI Uset yI l) := by
      intro s hs
      rw [Finset.mem_inter] at hs ⊢
      obtain ⟨hsAC, hsF⟩ := hs
      rw [Finset.mem_inter] at hsAC
      obtain ⟨hsA, hsC⟩ := hsAC
      have hCdef : rt.collisionEvent (D := D) hDI r1 r2 Uset yI l =
          rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI ∪
            Sel := rfl
      rw [hCdef, Finset.mem_union] at hsC
      rcases hsC with hOld | hSel
      · refine ⟨?_, hsF⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hsA, hOld⟩))
      · refine ⟨?_, hsF⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hsA, hSel⟩))
    have hmono := rt.extendedAcceptedMass_mono B hpos hE K h δ τ c0 hphase hU
      uI yI huU hyB r1 r2 hn l hsubset
    have hset : (((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l)
            Uset yI) ∪ (A ∩ Sel)) ∩ rt.liftedFiber D hDI Uset yI l) =
        ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l) Uset yI) ∩
            rt.liftedFiber D hDI Uset yI l) ∪
          ((A ∩ Sel) ∩ rt.liftedFiber D hDI Uset yI l) :=
      Finset.union_inter_distrib_right _ _ _
    rw [hset] at hmono
    exact le_trans hmono
      (rt.extendedAcceptedMass_union_le (D := D) (hDI := hDI) B hpos hE K h
        δ τ c0 hphase hU uI yI huU hyB r1 r2 hn l _ _)
  have hsum_split :
      (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn l
          ((A ∩ rt.collisionEvent (D := D) hDI r1 r2 Uset yI l) ∩
            rt.liftedFiber D hDI Uset yI l)) ≤
        (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
            uI yI huU hyB r1 r2 hn l
            ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l)
                Uset yI) ∩ rt.liftedFiber D hDI Uset yI l)) +
          (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
            uI yI huU hyB r1 r2 hn l
            ((A ∩ Sel) ∩ rt.liftedFiber D hDI Uset yI l)) := by
    calc
      (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn l
          ((A ∩ rt.collisionEvent (D := D) hDI r1 r2 Uset yI l) ∩
            rt.liftedFiber D hDI Uset yI l))
          ≤ ∑ l ∈ L, (rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn l
              ((A ∩ rt.oldEventLift (rt.oldDataCollisionEvent hDI r1 r2 l)
                  Uset yI) ∩ rt.liftedFiber D hDI Uset yI l) +
            rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn l
              ((A ∩ Sel) ∩ rt.liftedFiber D hDI Uset yI l)) :=
            Finset.sum_le_sum (fun l _ => hsplit_l l)
      _ = _ := Finset.sum_add_distrib
  have hold := rt.liftedAcceptedMass_oldDataCollision_le (D := D) (hDI := hDI)
    (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 h12 hn hNr rdata0 ε L hF hTpos hAtom hx0
  have hsel := rt.liftedAcceptedMass_selectedRootCollision_le (D := D)
    (hDI := hDI) (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0 hphase hU
    uI yI huU hyB r1 r2 h12 hn rdata0 ε L
  calc
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn L (A ∩ rt.nonEmbeddingEvent B Uset yI)
        ≤ ∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn l
            ((A ∩ rt.collisionEvent (D := D) hDI r1 r2 Uset yI l) ∩
              rt.liftedFiber D hDI Uset yI l) := hroute
    _ ≤ _ := hsum_split
    _ ≤ C_old * (∑ l ∈ L, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l)) +
          (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) := by
        exact add_le_add hold hsel

set_option maxHeartbeats 3000000 in
theorem liftedAcceptedMass_acceptedEmbedding_ge_of_collisionBound {D : Finset V}
    {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    {κ : ℝ} (hNr : B.IsNearRegular κ)
    (rdata0 : rt.ResampleData U Uset yI) {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
        (((Fintype.card (rt.PairIndex D) : ℝ) +
            (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
          ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
            ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
            (Fintype.card (rt.NewRootPairIndex D) : ℝ)) * (κ / B.avgDegree)) *
          (∑ l ∈ (rt.phaseEvent B hpos hE D hDI K h τ ∩
              rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image
              (rt.phaseCoords D hDI),
            rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) -
        (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn
        ((rt.phaseEvent B hpos hE D hDI K h τ ∩
            rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image
          (rt.phaseCoords D hDI))
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ∩
          rt.embeddingEvent B Uset yI) := by
  classical
  let Lset : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    (rt.phaseEvent B hpos hE D hDI K h τ ∩
      rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)
  let A : Finset (rt.ExtSample U Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let C_old : ℝ :=
    ((Fintype.card (rt.PairIndex D) : ℝ) +
        (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
      ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
        ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
        (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
        (κ / B.avgDegree)
  let S_L : ℝ := ∑ l ∈ Lset, rt.acceptedMass B hpos hE D hDI K h l
    (rt.phaseFiber D hDI l)
  change ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
      (C_old * S_L) - (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) ≤
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn Lset
      (A ∩ rt.embeddingEvent B Uset yI)
  have hbase := rt.liftedAcceptedMass_acceptedEmbedding_ge (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0
    (ε := ε) hε
  have hbase' : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
        rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn Lset
          (A ∩ rt.nonEmbeddingEvent B Uset yI) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn Lset
        (A ∩ rt.embeddingEvent B Uset yI) := by
    simpa only [Lset, A] using hbase
  have hF' : ∀ l ∈ Lset,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
    intro l hl hAcc
    exact lt_of_lt_of_le hAcc
      (rt.acceptedMass_le_innerPhaseLaw_prob (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase l)
  have hTpos' : ∀ l ∈ Lset,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∀ J : ↥(rt.components D),
          0 < rt.localTotal B hpos D hDI K h l J := by
    intro l hl hAcc J
    exact rt.localTotal_pos_of_acceptedMass_pos (D := D) (hDI := hDI)
      B hpos hE K h δ τ c0 hphase l hAcc J
  have hAtom' : ∀ l ∈ Lset,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
          rt.localAtom B hpos D hDI K h l J v a ≤
            (δ / τ) * rt.localTotal B hpos D hDI K h l J := by
    intro l hl hAcc J v a
    have hl' : l ∈ (rt.phaseEvent B hpos hE D hDI K h τ ∩
        rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image
        (rt.phaseCoords D hDI) := by
      simpa only [Lset] using hl
    exact rt.localAtom_le_of_mem_phaseEventImage (D := D) (hDI := hDI)
      (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0 hphase hU yI hyB ε
      hl' hAcc J v a
  have hx0' : ∀ l ∈ Lset,
      0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) →
        ∃ x0 : ↥rt.I → U, x0 ∈ rt.innerFiber D hDI l := by
    intro l hl hAcc
    exact rt.exists_innerFiber_of_acceptedMass_pos (D := D) (hDI := hDI)
      B hpos hE K h δ τ c0 hphase l hAcc
  have hN := rt.liftedAcceptedMass_nonEmbedding_le_bound (D := D) (hDI := hDI)
    (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 h12 hn huy hr1 hr2 hNr rdata0 ε Lset hF' hTpos' hAtom' hx0'
  have hN' : rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h
        δ τ c0 hphase hU uI yI huU hyB r1 r2 hn Lset
        (A ∩ rt.nonEmbeddingEvent B Uset yI) ≤
      C_old * S_L + (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) := by
    simpa only [C_old, S_L, A] using hN
  linarith

set_option maxHeartbeats 3000000 in
theorem liftedAcceptedMass_acceptedEmbedding_ge_of_collisionBound_sum_le_one
    {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    {κ : ℝ} (hNr : B.IsNearRegular κ)
    (rdata0 : rt.ResampleData U Uset yI) {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
        ((((Fintype.card (rt.PairIndex D) : ℝ) +
            (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
          ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
            ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
            (Fintype.card (rt.NewRootPairIndex D) : ℝ)) * (κ / B.avgDegree)) +
          (2 * (Fintype.card V : ℝ) + 1) * (δ / τ)) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn
        ((rt.phaseEvent B hpos hE D hDI K h τ ∩
            rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image
          (rt.phaseCoords D hDI))
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
            h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ∩
          rt.embeddingEvent B Uset yI) := by
  classical
  let Lset : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
    (rt.phaseEvent B hpos hE D hDI K h τ ∩
      rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)
  let A : Finset (rt.ExtSample U Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let C_old : ℝ :=
    ((Fintype.card (rt.PairIndex D) : ℝ) +
        (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ / τ) +
      ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
        ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
        (Fintype.card (rt.NewRootPairIndex D) : ℝ)) * (κ / B.avgDegree)
  let C_sel : ℝ := (2 * (Fintype.card V : ℝ) + 1) * (δ / τ)
  change ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
      (C_old + C_sel) ≤
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn Lset
      (A ∩ rt.embeddingEvent B Uset yI)
  have hmain := rt.liftedAcceptedMass_acceptedEmbedding_ge_of_collisionBound
    (D := D) (hDI := hDI) (Uset := Uset) (yI := yI) B hpos hE K h δ τ c0
    hphase hU uI yI huU hyB
    r1 r2 h12 hn huy hr1 hr2 hNr rdata0 (ε := ε) hε
  have hmain' : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
        (C_old * (∑ l ∈ Lset, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l))) - C_sel ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn Lset
        (A ∩ rt.embeddingEvent B Uset yI) := by
    simpa only [Lset, A, C_old, C_sel] using hmain
  have hsum := rt.sum_acceptedMass_phaseFiber_le_one (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase Lset
  have hC_nonneg : 0 ≤ C_old := by
    dsimp only [C_old]
    apply add_nonneg
    · apply mul_nonneg
      · exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact div_nonneg hphase.2.2.1 (le_of_lt hphase.1)
    · apply mul_nonneg
      · apply add_nonneg
        · apply add_nonneg
          · exact Nat.cast_nonneg _
          · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact Nat.cast_nonneg _
      · exact div_nonneg (le_of_lt hNr.1) (le_of_lt (B.avgDegree_pos hn hE))
  have hmul : C_old * (∑ l ∈ Lset, rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l)) ≤ C_old := by
    calc C_old * (∑ l ∈ Lset, rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l))
        ≤ C_old * 1 := mul_le_mul_of_nonneg_left hsum hC_nonneg
      _ = C_old := by ring
  linarith

end LeafRootedTree

end LeafCondition
