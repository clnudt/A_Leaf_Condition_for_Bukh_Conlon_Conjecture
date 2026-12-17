import LeafCondition.PhaseOldData
import LeafCondition.ResamplingCollision
import LeafCondition.PhaseFactorization
import Mathlib

/-!
# Collision events not involving the two selected roots

The base collision bounds in `PhaseFactorization` cover all new roots.  For the
extended law, collisions involving the two resampled roots are handled by the
resampling atom bounds, while the remaining collisions depend only on the old
data.  This file defines the restricted new-root collision events and proves
that they are subsets of the full base events.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

lemma FinProb.bind_prob {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (K : α → FinProb β)
    (E : Finset β) :
    (p.bind K).prob E = ∑ a, p.mass a * (K a).prob E := by
  classical
  rw [FinProb.prob]
  simp only [FinProb.bind_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  rfl

lemma FinProb.prob_union_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) :
    p.prob (s ∪ t) ≤ p.prob s + p.prob t := by
  classical
  have hdisj : Disjoint s (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hset : s ∪ t = s ∪ (t \ s) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hset, FinProb.prob_union_of_disjoint p hdisj]
  have hle : p.prob (t \ s) ≤ p.prob t := FinProb.prob_mono p Finset.sdiff_subset
  linarith

lemma apply_of_eq_dep {α : Type*} {β : α → Type*} {γ : Type*}
    (f : (a : α) → β a → γ) {a b : α} (h : a = b) (z : β a) :
    f a z = f b (h ▸ z) := by
  cases h
  rfl

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The new roots other than the two selected roots. -/
abbrev OtherNewRoot (D : Finset V) (r1 r2 : ↥(rt.Rset D)) : Type _ :=
  {r : ↥(rt.Rset D) // r ≠ r1 ∧ r ≠ r2}

abbrev NewRootLIndexExcl (D : Finset V) (r1 r2 : ↥(rt.Rset D)) : Type _ :=
  Σ r : rt.OtherNewRoot D r1 r2, (↥D ⊕ ↥(rt.Rset (rt.I \ D)))

abbrev NewRootOldIndexExcl (D : Finset V) (r1 r2 : ↥(rt.Rset D)) : Type _ :=
  Σ r : rt.OtherNewRoot D r1 r2, Σ J : ↥(rt.components D), (↥J.1 × U)

abbrev NewRootPairIndexExcl (D : Finset V) (r1 r2 : ↥(rt.Rset D)) : Type _ :=
  Σ r : rt.OtherNewRoot D r1 r2, rt.OtherNewRoot D r1 r2

set_option maxHeartbeats 1000000 in
lemma extendedLaw_prob_eq_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (E : Finset (rt.ExtSample U Uset yI)) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob E =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn x g).prob
              (Finset.univ.filter (fun rdata =>
                rt.assemble hU r1 r2 x g rdata ∈ E)) := by
  classical
  let p := rt.innerLaw B hpos hE
  let q := fun x : ↥rt.I → U => rt.otherBlockLaw B hpos D K x r1 r2
  let k := fun (x : ↥rt.I → U)
      (g : (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U) =>
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn x g
  let m := fun (x : ↥rt.I → U)
      (g : (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U) =>
    (k x g).map (rt.assemble hU r1 r2 x g)
  let Kx := fun x : ↥rt.I → U => (q x).bind (fun g => m x g)
  have hlaw : rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn = p.bind Kx := rfl
  rw [hlaw, FinProb.bind_prob]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  change (Kx x).prob E = ∑ g,
    (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
      (k x g).prob (Finset.univ.filter (fun rdata =>
        rt.assemble hU r1 r2 x g rdata ∈ E))
  rw [FinProb.bind_prob]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  change ((k x g).map (rt.assemble hU r1 r2 x g)).prob E =
    (k x g).prob (Finset.univ.filter (fun rdata =>
      rt.assemble hU r1 r2 x g rdata ∈ E))
  exact FinProb.prob_map (p := k x g) (f := rt.assemble hU r1 r2 x g) (t := E)

lemma blockOf_rootBlockIndex_eq_inr {D : Finset V} {w : ↥rt.R}
    {r : ↥(rt.Rset D)} (hw : w = ⟨r.1, rt.Rset_subset_R D r.2⟩) :
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w =
      Sum.inr r := by
  have hmem : w ∈ rt.rootBlockIndex D (Sum.inr r) :=
    (rt.mem_rootBlockIndex_inr D r w).mpr hw
  exact (LeafCondition.eq_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
    hmem).symm

lemma assemble_selected_value_left {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.assemble hU r1 r2 x g rdata).1.2
        ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = rdata.2.1 := by
  classical
  let r1root : ↥rt.R := ⟨r1.1, rt.Rset_subset_R D r1.2⟩
  let full : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U :=
    fun b =>
      if h1 : b = Sum.inr r1 then
        h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1)
      else if h2 : b = Sum.inr r2 then
        h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2)
      else g ⟨b, h1, h2⟩
  change ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm full) r1root = rdata.2.1
  rw [LeafCondition.blockEquiv_symm_apply]
  have hb : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r1root =
      Sum.inr r1 :=
    rt.blockOf_rootBlockIndex_eq_inr (r := r1) rfl
  have hfull : full (Sum.inr r1) =
      fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1 := by
    funext z
    simp [full]
  have hstep := apply_of_eq_dep full hb
    ⟨r1root, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) r1root⟩
  rw [hstep, hfull]

lemma assemble_selected_value_right {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.assemble hU r1 r2 x g rdata).1.2
        ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = rdata.2.2 := by
  classical
  let r2root : ↥rt.R := ⟨r2.1, rt.Rset_subset_R D r2.2⟩
  let full : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U :=
    fun b =>
      if h1 : b = Sum.inr r1 then
        h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1)
      else if h2 : b = Sum.inr r2 then
        h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2)
      else g ⟨b, h1, h2⟩
  change ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm full) r2root = rdata.2.2
  rw [LeafCondition.blockEquiv_symm_apply]
  have hb : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r2root =
      Sum.inr r2 :=
    rt.blockOf_rootBlockIndex_eq_inr (r := r2) rfl
  have hne : r2 ≠ r1 := Ne.symm h12
  have hfull : full (Sum.inr r2) =
      fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2 := by
    funext z
    simp [full, hne]
  have hstep := apply_of_eq_dep full hb
    ⟨r2root, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) r2root⟩
  rw [hstep, hfull]

lemma fullMap_assemble_selected_value_left {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I} (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r1.1 = rdata.2.1 := by
  have h := rt.fullMap_root (rt.assemble hU r1 r2 x g rdata).1
    (r := ⟨r1.1, rt.Rset_subset_R D r1.2⟩)
  exact h.trans (rt.assemble_selected_value_left hU r1 r2 x g rdata)

lemma fullMap_assemble_selected_value_right {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I} (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (h12 : r1 ≠ r2) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r2.1 = rdata.2.2 := by
  have h := rt.fullMap_root (rt.assemble hU r1 r2 x g rdata).1
    (r := ⟨r2.1, rt.Rset_subset_R D r2.2⟩)
  exact h.trans (rt.assemble_selected_value_right hU r1 r2 h12 x g rdata)

lemma sameOtherBlocks_apply_of_ne {D : Finset V}
    (r1 r2 : ↥(rt.Rset D)) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') (w0 : ↥rt.R)
    (h1 : w0 ≠ ⟨r1.1, rt.Rset_subset_R D r1.2⟩)
    (h2 : w0 ≠ ⟨r2.1, rt.Rset_subset_R D r2.2⟩) :
    w w0 = w' w0 := by
  obtain ⟨b, hb_mem, _⟩ := rt.exists_unique_rootBlock D w0
  have hb_ne1 : b ≠ Sum.inr r1 := by
    intro hb
    have hmem : w0 ∈ rt.rootBlockIndex D (Sum.inr r1) := by
      rw [← hb]
      exact hb_mem
    exact h1 ((rt.mem_rootBlockIndex_inr D r1 w0).mp hmem)
  have hb_ne2 : b ≠ Sum.inr r2 := by
    intro hb
    have hmem : w0 ∈ rt.rootBlockIndex D (Sum.inr r2) := by
      rw [← hb]
      exact hb_mem
    exact h2 ((rt.mem_rootBlockIndex_inr D r2 w0).mp hmem)
  have hb_eq := h ⟨b, hb_ne1, hb_ne2⟩
  exact congrFun hb_eq ⟨w0, hb_mem⟩

lemma fullMap_assemble_eq_of_ne {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata1 rdata2 : rt.ResampleData U Uset yI) (v : V)
    (hv1 : v ≠ r1.1) (hv2 : v ≠ r2.1) :
    rt.fullMap (rt.assemble hU r1 r2 x g rdata1).1 v =
      rt.fullMap (rt.assemble hU r1 r2 x g rdata2).1 v := by
  by_cases hvI : v ∈ rt.I
  · have h1 := rt.fullMap_inner (u := ⟨v, hvI⟩)
      (rt.assemble hU r1 r2 x g rdata1).1
    have h2 := rt.fullMap_inner (u := ⟨v, hvI⟩)
      (rt.assemble hU r1 r2 x g rdata2).1
    simpa using h1.trans h2.symm
  · have hvR : v ∈ rt.R := (rt.not_mem_I_iff).mp hvI
    let vR : ↥rt.R := ⟨v, hvR⟩
    have h1 := rt.fullMap_root (r := vR) (rt.assemble hU r1 r2 x g rdata1).1
    have h2 := rt.fullMap_root (r := vR) (rt.assemble hU r1 r2 x g rdata2).1
    have hsame := rt.sameOtherBlocks_apply_of_ne r1 r2
      (rt.assemble_sameOtherBlocks hU r1 r2 x g rdata1 rdata2) vR
      (by
        intro h
        have := congrArg Subtype.val h
        exact hv1 (by simpa [vR] using this))
      (by
        intro h
        have := congrArg Subtype.val h
        exact hv2 (by simpa [vR] using this))
    simpa [vR] using h1.trans (hsame.trans h2.symm)

noncomputable def otherValueSet {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata0 : rt.ResampleData U Uset yI) : Finset U :=
  (Finset.univ \ {r1.1, r2.1}).image (fun v : V =>
    rt.fullMap (rt.assemble hU r1 r2 x g rdata0).1 v)

lemma otherValueSet_card_le {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata0 : rt.ResampleData U Uset yI) :
    (rt.otherValueSet hU r1 r2 x g rdata0).card ≤ Fintype.card V := by
  change ((Finset.univ \ {r1.1, r2.1}).image (fun v : V =>
    rt.fullMap (rt.assemble hU r1 r2 x g rdata0).1 v)).card ≤ Fintype.card V
  calc
    ((Finset.univ \ {r1.1, r2.1}).image (fun v : V =>
        rt.fullMap (rt.assemble hU r1 r2 x g rdata0).1 v)).card
        ≤ (Finset.univ \ {r1.1, r2.1} : Finset V).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card Finset.sdiff_subset
    _ = Fintype.card V := Finset.card_univ

lemma otherValueSet_eq_of_rdata {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata rdata0 : rt.ResampleData U Uset yI) :
    (Finset.univ \ {r1.1, r2.1}).image (fun v : V =>
        rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 v) =
      rt.otherValueSet hU r1 r2 x g rdata0 := by
  change (Finset.univ \ {r1.1, r2.1}).image (fun v : V =>
      rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 v) =
    (Finset.univ \ {r1.1, r2.1}).image (fun v : V =>
      rt.fullMap (rt.assemble hU r1 r2 x g rdata0).1 v)
  apply Finset.image_congr
  intro v hv
  have hvnot := (Finset.mem_sdiff.mp hv).2
  have hv1 : v ≠ r1.1 := by
    intro h
    exact hvnot (by simp [h])
  have hv2 : v ≠ r2.1 := by
    intro h
    exact hvnot (by simp [h])
  exact rt.fullMap_assemble_eq_of_ne hU r1 r2 x g rdata rdata0 v hv1 hv2

noncomputable def selectedRootCollisionEvent {D : Finset V}
    (r1 r2 : ↥(rt.Rset D)) (Uset : Finset V) (yI : ↥rt.I) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s =>
    let w := s.1.2
    let a1 := w ⟨r1.1, rt.Rset_subset_R D r1.2⟩
    let a2 := w ⟨r2.1, rt.Rset_subset_R D r2.2⟩
    let A := (Finset.univ \ {r1.1, r2.1}).image (fun v : V => rt.fullMap s.1 v)
    a1 ∈ A ∨ a2 ∈ A ∨ a1 = a2)

lemma mem_selectedRootCollisionEvent {D : Finset V}
    (r1 r2 : ↥(rt.Rset D)) (Uset : Finset V) (yI : ↥rt.I)
    {s : rt.ExtSample U Uset yI} :
    s ∈ rt.selectedRootCollisionEvent r1 r2 Uset yI ↔
      (let w := s.1.2
       let a1 := w ⟨r1.1, rt.Rset_subset_R D r1.2⟩
       let a2 := w ⟨r2.1, rt.Rset_subset_R D r2.2⟩
       let A := (Finset.univ \ {r1.1, r2.1}).image (fun v : V => rt.fullMap s.1 v)
       a1 ∈ A ∨ a2 ∈ A ∨ a1 = a2) := by
  simp [selectedRootCollisionEvent]

lemma assemble_mem_selectedRootCollisionEvent_iff_of_option_some
    {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata rdata0 : rt.ResampleData U Uset yI)
    (z' : ↥(rt.Bset Uset \ {yI.1}) → U) (hz : rdata.1 = some z') :
    rt.assemble hU r1 r2 x g rdata ∈
        rt.selectedRootCollisionEvent r1 r2 Uset yI ↔
      rdata ∈ rt.selectedRootHitSetEvent
          (rt.otherValueSet hU r1 r2 x g rdata0) Uset yI ∪
        rt.selectedPairCollisionEvent Uset yI := by
  classical
  let s := rt.assemble hU r1 r2 x g rdata
  have ha1 : s.1.2 ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = rdata.2.1 :=
    rt.assemble_selected_value_left hU r1 r2 x g rdata
  have ha2 : s.1.2 ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = rdata.2.2 :=
    rt.assemble_selected_value_right hU r1 r2 h12 x g rdata
  have hA : (Finset.univ \ {r1.1, r2.1}).image (fun v : V => rt.fullMap s.1 v) =
      rt.otherValueSet hU r1 r2 x g rdata0 :=
    rt.otherValueSet_eq_of_rdata hU r1 r2 x g rdata rdata0
  change s ∈ rt.selectedRootCollisionEvent r1 r2 Uset yI ↔
    rdata ∈ rt.selectedRootHitSetEvent
        (rt.otherValueSet hU r1 r2 x g rdata0) Uset yI ∪
      rt.selectedPairCollisionEvent Uset yI
  simp only [rt.mem_selectedRootCollisionEvent, rt.mem_selectedRootHitSetEvent,
    rt.mem_selectedPairCollisionEvent, Finset.mem_union, ha1, ha2, hA, hz]
  tauto

lemma assemble_comparisonEvent_option_some {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {hU : Uset ∈ rt.components D}
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    {ε : ℝ}
    (hcomp : rt.assemble hU r1 r2 x g rdata ∈
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) :
    ∃ z', rdata.1 = some z' := by
  classical
  have h := hcomp
  rw [show rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε =
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        let x : ↥rt.I → U := s.1.1
        let f : ↥(rt.Rset Uset) → U := rt.localW Uset s.1
        let b : U := x ⟨yI.1, rt.Bset_subset_I Uset hyB⟩
        let z : ↥(rt.Bset Uset \ {yI.1}) → U := rt.zOnB Uset yI.1 x
        match s.2 with
        | none => False
        | some z' =>
            rt.theta B hpos hE D K hU yI f z b ≤
              rt.theta B hpos hE D K hU yI f z' b ∧
            ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f b) from rfl] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [rt.assemble_snd hU r1 r2 x g rdata] at h
  cases hz : rdata.1 with
  | none => simp [hz] at h
  | some z' => exact ⟨z', rfl⟩

lemma defaultResamplingLaw_prob_option_ne_none_zero
    (B : BipartiteHost U) (hn : 0 < B.n) (Uset : Finset V) (yI : ↥rt.I) :
    (rt.defaultResamplingLaw B hn Uset yI).prob
        (Finset.univ.filter (fun p : rt.ResampleData U Uset yI => p.1 ≠ none)) = 0 := by
  classical
  rw [FinProb.prob]
  let a0 : U :=
    Classical.choice (Fintype.card_pos_iff.mp
      (by simpa [BipartiteHost.n] using hn))
  change (∑ p ∈ Finset.univ.filter (fun p : rt.ResampleData U Uset yI => p.1 ≠ none),
    (if p = (none, a0, a0) then 1 else 0)) = 0
  apply Finset.sum_eq_zero
  intro p hp
  have hpnone : p.1 ≠ none := (Finset.mem_filter.mp hp).2
  have hne : p ≠ (none, a0, a0) := by
    intro h
    apply hpnone
    rw [h]
  simp [hne]

lemma extendedKernel_eq_default_of_not_pos {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hF : ¬ 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g = rt.defaultResamplingLaw B hn Uset yI := by
  classical
  change (let f : ↥(rt.Rset Uset) → U := rt.fOf hU r1 r2 g
          let b : U := rt.bOf hyB x
          if hF' : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
              (rt.eventW D hU f ∩ rt.eventXy yI b) then
            rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB f b hF'
          else
            rt.defaultResamplingLaw B hn Uset yI) =
    rt.defaultResamplingLaw B hn Uset yI
  rw [dif_neg hF]

set_option maxHeartbeats 1000000 in
lemma extendedKernel_comparison_selectedRootCollision_prob_le
    {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    {ε : ℝ} :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g).prob
      (Finset.univ.filter (fun rdata : rt.ResampleData U Uset yI =>
        rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
          rt.selectedRootCollisionEvent r1 r2 Uset yI))
    ≤ (2 * ((rt.otherValueSet hU r1 r2 x g rdata0).card : ℝ) + 1) * (δ / τ) := by
  classical
  let A := rt.otherValueSet hU r1 r2 x g rdata0
  let H := rt.selectedRootHitSetEvent A Uset yI
  let Q : Finset (rt.ResampleData U Uset yI) := rt.selectedPairCollisionEvent Uset yI
  let P := Finset.univ.filter (fun rdata : rt.ResampleData U Uset yI =>
    rt.assemble hU r1 r2 x g rdata ∈
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
      rt.selectedRootCollisionEvent r1 r2 Uset yI)
  have hτ : 0 < τ := hphase.1
  have hδ : 0 ≤ δ := hphase.2.2.1
  have hδτ_nonneg : 0 ≤ δ / τ := div_nonneg hδ (le_of_lt hτ)
  change (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).prob P ≤
    (2 * (A.card : ℝ) + 1) * (δ / τ)
  by_cases hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))
  · have hK : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g =
        rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF :=
      rt.extendedKernel_eq_resamplingLaw_of_pos (D := D) (Uset := Uset) (yI := yI)
        B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn x g hF
    rw [hK]
    have hPsub : P ⊆ H ∪ Q := by
      intro rdata hrdata
      have hmem : rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
          rt.selectedRootCollisionEvent r1 r2 Uset yI :=
        (Finset.mem_filter.mp hrdata).2
      obtain ⟨hcomp, hcoll⟩ := Finset.mem_inter.mp hmem
      obtain ⟨z', hz⟩ := rt.assemble_comparisonEvent_option_some (D := D)
        (Uset := Uset) (yI := yI) (hU := hU)
        B hpos hE K uI yI huU hyB r1 r2 x g rdata hcomp
      have hiff := rt.assemble_mem_selectedRootCollisionEvent_iff_of_option_some
        hU r1 r2 h12 x g rdata rdata0 z' hz
      exact hiff.mp hcoll
    calc
      (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).prob P
          ≤ (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
              (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).prob (H ∪ Q) :=
            FinProb.prob_mono _ hPsub
      _ ≤ (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
              (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).prob H +
            (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
              (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).prob Q :=
            FinProb.prob_union_le _ H Q
      _ ≤ 2 * (A.card : ℝ) * (δ / τ) + δ / τ := by
            apply add_le_add
            · exact rt.resamplingLaw_prob_hit_set_le B hpos hE D hDI K h δ τ c0
                hphase hU uI yI huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF A
            · exact rt.resamplingLaw_prob_selectedPairCollision_le B hpos hE D hDI
                K h δ τ c0 hphase hU uI yI huU hyB (rt.fOf hU r1 r2 g)
                (rt.bOf hyB x) hF
      _ = (2 * (A.card : ℝ) + 1) * (δ / τ) := by ring
  · have hK : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g = rt.defaultResamplingLaw B hn Uset yI :=
      rt.extendedKernel_eq_default_of_not_pos (D := D) (Uset := Uset) (yI := yI)
        B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn x g hF
    rw [hK]
    have hPsub : P ⊆ Finset.univ.filter
        (fun p : rt.ResampleData U Uset yI => p.1 ≠ none) := by
      intro rdata hrdata
      have hmem : rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
          rt.selectedRootCollisionEvent r1 r2 Uset yI :=
        (Finset.mem_filter.mp hrdata).2
      obtain ⟨hcomp, _⟩ := Finset.mem_inter.mp hmem
      obtain ⟨z', hz⟩ := rt.assemble_comparisonEvent_option_some (D := D)
        (Uset := Uset) (yI := yI) (hU := hU)
        B hpos hE K uI yI huU hyB r1 r2 x g rdata hcomp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hz]
      exact Option.some_ne_none z'
    have hle : (rt.defaultResamplingLaw B hn Uset yI).prob P ≤ 0 := by
      calc
        (rt.defaultResamplingLaw B hn Uset yI).prob P
            ≤ (rt.defaultResamplingLaw B hn Uset yI).prob
                (Finset.univ.filter
                  (fun p : rt.ResampleData U Uset yI => p.1 ≠ none)) :=
              FinProb.prob_mono _ hPsub
        _ = 0 := rt.defaultResamplingLaw_prob_option_ne_none_zero B hn Uset yI
    have hcard : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hcoef : 0 ≤ 2 * (A.card : ℝ) + 1 := by linarith
    have hnonneg : 0 ≤ (2 * (A.card : ℝ) + 1) * (δ / τ) :=
      mul_nonneg hcoef hδτ_nonneg
    linarith

lemma liftedAcceptedMass_le_prob {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (S : Finset (rt.ExtSample U Uset yI)) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn L S ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob S := by
  classical
  let T : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) → Finset (rt.ExtSample U Uset yI) :=
    fun l => S ∩ rt.liftedFiber D hDI Uset yI l
  have hdisj : (↑L : Set (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).PairwiseDisjoint T := by
    intro l _ l' _ hne
    change Disjoint (T l) (T l')
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_inter] at hs hs'
    exact (Finset.disjoint_left.mp (rt.liftedFiber_disjoint (D := D) (hDI := hDI)
      (Uset := Uset) (yI := yI) hne)) hs.2 hs'.2
  have hsum := rt.sum_extendedAcceptedMass_le_prob (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn L T hdisj
  have hsub : L.biUnion T ⊆ S := by
    intro s hs
    obtain ⟨l, _, hsl⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_inter.mp hsl).1
  have hprob := FinProb.prob_mono
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn)
    hsub
  change (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn l (T l)) ≤
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob S
  exact le_trans hsum hprob

set_option maxHeartbeats 1000000 in
lemma extendedLaw_prob_comparison_selectedRootCollision_le
    {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI) (ε : ℝ) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
      (rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
        rt.selectedRootCollisionEvent r1 r2 Uset yI) ≤
      (2 * (Fintype.card V : ℝ) + 1) * (δ / τ) := by
  classical
  let Bbound : ℝ := (2 * (Fintype.card V : ℝ) + 1) * (δ / τ)
  have hδτ_nonneg : 0 ≤ δ / τ := div_nonneg hphase.2.2.1 (le_of_lt hphase.1)
  rw [rt.extendedLaw_prob_eq_sum B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
    (rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
      rt.selectedRootCollisionEvent r1 r2 Uset yI)]
  have hsum_le :
      (∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn x g).prob
              (Finset.univ.filter (fun rdata =>
                rt.assemble hU r1 r2 x g rdata ∈
                  rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
                  rt.selectedRootCollisionEvent r1 r2 Uset yI))) ≤ Bbound := by
    calc
      (∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn x g).prob
              (Finset.univ.filter (fun rdata =>
                rt.assemble hU r1 r2 x g rdata ∈
                  rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
                  rt.selectedRootCollisionEvent r1 r2 Uset yI)))
          ≤ ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
              ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
                  ↥(rt.rootBlockIndex D b.1) → U,
                (rt.otherBlockLaw B hpos D K x r1 r2).mass g * Bbound := by
            apply Finset.sum_le_sum
            intro x _
            apply mul_le_mul_of_nonneg_left _ (FinProb.mass_nonneg _ x)
            apply Finset.sum_le_sum
            intro g _
            apply mul_le_mul_of_nonneg_left _ (FinProb.mass_nonneg _ g)
            have hK := rt.extendedKernel_comparison_selectedRootCollision_prob_le
              (D := D) (hDI := hDI) (Uset := Uset) (ε := ε)
              B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0 x g
            have hcard := rt.otherValueSet_card_le hU r1 r2 x g rdata0
            have hcardR : ((rt.otherValueSet hU r1 r2 x g rdata0).card : ℝ) ≤
                (Fintype.card V : ℝ) := by exact_mod_cast hcard
            have hcoef : 2 * ((rt.otherValueSet hU r1 r2 x g rdata0).card : ℝ) + 1 ≤
                2 * (Fintype.card V : ℝ) + 1 := by linarith
            exact le_trans hK (mul_le_mul_of_nonneg_right hcoef hδτ_nonneg)
      _ = Bbound := by
            have hother : ∀ x : ↥rt.I → U,
                (∑ g : (b : rt.OtherBlockIndex D r1 r2) →
                    ↥(rt.rootBlockIndex D b.1) → U,
                  (rt.otherBlockLaw B hpos D K x r1 r2).mass g * Bbound) =
                  Bbound := by
              intro x
              rw [← Finset.sum_mul, (rt.otherBlockLaw B hpos D K x r1 r2).sum_mass,
                one_mul]
            simp_rw [hother]
            rw [← Finset.sum_mul, (rt.innerLaw B hpos hE).sum_mass, one_mul]
  exact hsum_le

noncomputable def newRootLCollisionEventExcl (D : Finset V) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.NewRootLIndexExcl D r1 r2)).biUnion
    (fun p => (rt.phaseFiber D hDI l).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1.1 = rt.constBlock D p.1.1 (l p.2)))

noncomputable def newRootOldCollisionEventExcl (D : Finset V) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.NewRootOldIndexExcl (U := U) D r1 r2)).biUnion
    (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1.1 = rt.constBlock D p.1.1 p.2.2.2))

noncomputable def newRootNewRootCollisionEventExcl (D : Finset V) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.NewRootPairIndexExcl D r1 r2)).biUnion
    (fun p => if p.1.1 = p.2.1 then ∅ else
      rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1)

lemma newRootLCollisionEventExcl_subset {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.newRootLCollisionEventExcl D hDI r1 r2 l ⊆
      rt.newRootLCollisionEvent D hDI l := by
  intro ω hω
  have hEx : rt.newRootLCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootLIndexExcl D r1 r2)).biUnion
        (fun p => (rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1.1 =
            rt.constBlock D p.1.1 (l p.2))) := rfl
  have hFull : rt.newRootLCollisionEvent D hDI l =
      (Finset.univ : Finset (rt.NewRootLIndex D)).biUnion
        (fun p => (rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 =
            rt.constBlock D p.1 (l p.2))) := rfl
  rw [hEx] at hω
  rw [hFull]
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
  refine Finset.mem_biUnion.mpr ⟨⟨p.1.1, p.2⟩, Finset.mem_univ _, ?_⟩
  exact hp

lemma newRootOldCollisionEventExcl_subset {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.newRootOldCollisionEventExcl D hDI r1 r2 l ⊆
      rt.newRootOldCollisionEvent D hDI l := by
  intro ω hω
  have hEx : rt.newRootOldCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootOldIndexExcl (U := U) D r1 r2)).biUnion
        (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1.1 =
            rt.constBlock D p.1.1 p.2.2.2)) := rfl
  have hFull : rt.newRootOldCollisionEvent D hDI l =
      (Finset.univ : Finset (rt.NewRootOldIndex (U := U) D)).biUnion
        (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 =
            rt.constBlock D p.1 p.2.2.2)) := rfl
  rw [hEx] at hω
  rw [hFull]
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
  refine Finset.mem_biUnion.mpr ⟨⟨p.1.1, p.2⟩, Finset.mem_univ _, ?_⟩
  exact hp

lemma newRootNewRootCollisionEventExcl_subset {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l ⊆
      rt.newRootNewRootCollisionEvent D hDI l := by
  intro ω hω
  have hEx : rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootPairIndexExcl D r1 r2)).biUnion
        (fun p => if p.1.1 = p.2.1 then ∅ else
          rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1) := rfl
  have hFull : rt.newRootNewRootCollisionEvent D hDI l =
      (Finset.univ : Finset (rt.NewRootPairIndex D)).biUnion
        (fun p => if p.1 = p.2 then ∅ else
          rt.newRootPairCollisionEvent D hDI l p.1 p.2) := rfl
  rw [hEx] at hω
  rw [hFull]
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
  refine Finset.mem_biUnion.mpr ⟨⟨p.1.1, p.2.1⟩, Finset.mem_univ _, ?_⟩
  by_cases hEq : p.1.1 = p.2.1
  · exfalso
    have hfalse : ω ∈ (∅ : Finset (rt.Sample U)) := by simpa [hEq] using hp
    exact (Finset.notMem_empty ω) hfalse
  · simpa [hEq] using hp

lemma phaseFiber_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    {w w' : ↥rt.R → U} (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.phaseFiber D hDI l ↔ (x, w') ∈ rt.phaseFiber D hDI l) := by
  simp only [rt.mem_phaseFiber]
  rw [rt.phaseCoords_eq_of_sameOtherBlocks r1 r2 x h]

lemma oneAtomEvent_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U)
    (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.oneAtomEvent D hDI l J v a ↔
      (x, w') ∈ rt.oneAtomEvent D hDI l J v a) := by
  have hset : rt.oneAtomEvent D hDI l J v a =
      (rt.phaseFiber D hDI l).filter (fun ω => rt.localX J.2 ω v = a) := rfl
  rw [hset]
  constructor
  · intro hω
    rw [Finset.mem_filter] at hω ⊢
    obtain ⟨hpc, hlx⟩ := hω
    refine ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mp hpc, ?_⟩
    exact hlx
  · intro hω
    rw [Finset.mem_filter] at hω ⊢
    obtain ⟨hpc, hlx⟩ := hω
    refine ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mpr hpc, ?_⟩
    exact hlx

lemma newRootPairCollisionEvent_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    {r s : ↥(rt.Rset D)} (hr1 : r ≠ r1) (hr2 : r ≠ r2)
    (hs1 : s ≠ r1) (hs2 : s ≠ r2)
    {w w' : ↥rt.R → U} (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.newRootPairCollisionEvent D hDI l r s ↔
      (x, w') ∈ rt.newRootPairCollisionEvent D hDI l r s) := by
  have hset : rt.newRootPairCollisionEvent D hDI l r s =
      (Finset.univ : Finset U).biUnion
        (fun a => (rt.phaseFiber D hDI l).filter (fun ω =>
          rt.rootDBlocks D ω.2 r = rt.constBlock D r a ∧
          rt.rootDBlocks D ω.2 s = rt.constBlock D s a)) := rfl
  rw [hset]
  constructor
  · intro hω
    obtain ⟨a, _, hp⟩ := Finset.mem_biUnion.mp hω
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpc, hblk1, hblk2⟩ := hp
    refine ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mp hpc, ?_, ?_⟩
    · rw [← rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h hr1 hr2]
      exact hblk1
    · rw [← rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h hs1 hs2]
      exact hblk2
  · intro hω
    obtain ⟨a, _, hp⟩ := Finset.mem_biUnion.mp hω
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpc, hblk1, hblk2⟩ := hp
    refine ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mpr hpc, ?_, ?_⟩
    · rw [rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h hr1 hr2]
      exact hblk1
    · rw [rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h hs1 hs2]
      exact hblk2

lemma newRootLCollisionEventExcl_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    {w w' : ↥rt.R → U} (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.newRootLCollisionEventExcl D hDI r1 r2 l ↔
      (x, w') ∈ rt.newRootLCollisionEventExcl D hDI r1 r2 l) := by
  have hset : rt.newRootLCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootLIndexExcl D r1 r2)).biUnion
        (fun p => (rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1.1 =
            rt.constBlock D p.1.1 (l p.2))) := rfl
  rw [hset]
  constructor
  · intro hω
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpc, hblk⟩ := hp
    refine ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mp hpc, ?_⟩
    rw [← rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h p.1.2.1 p.1.2.2]
    exact hblk
  · intro hω
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpc, hblk⟩ := hp
    refine ⟨(rt.phaseFiber_sameOtherBlocks r1 r2 l x h).mpr hpc, ?_⟩
    rw [rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h p.1.2.1 p.1.2.2]
    exact hblk

lemma newRootOldCollisionEventExcl_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    {w w' : ↥rt.R → U} (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.newRootOldCollisionEventExcl D hDI r1 r2 l ↔
      (x, w') ∈ rt.newRootOldCollisionEventExcl D hDI r1 r2 l) := by
  have hset : rt.newRootOldCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootOldIndexExcl (U := U) D r1 r2)).biUnion
        (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1.1 =
            rt.constBlock D p.1.1 p.2.2.2)) := rfl
  rw [hset]
  constructor
  · intro hω
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hone, hblk⟩ := hp
    refine ⟨?_, ?_⟩
    · exact (rt.oneAtomEvent_sameOtherBlocks r1 r2 l p.2.1 p.2.2.1 p.2.2.2 x h).mp hone
    · rw [← rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h p.1.2.1 p.1.2.2]
      exact hblk
  · intro hω
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hone, hblk⟩ := hp
    refine ⟨?_, ?_⟩
    · exact (rt.oneAtomEvent_sameOtherBlocks r1 r2 l p.2.1 p.2.2.1 p.2.2.2 x h).mpr hone
    · rw [rt.rootDBlocks_eq_of_sameOtherBlocks_of_ne r1 r2 h p.1.2.1 p.1.2.2]
      exact hblk

lemma newRootNewRootCollisionEventExcl_sameOtherBlocks {D : Finset V} {hDI : D ⊆ rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    {w w' : ↥rt.R → U} (h : rt.SameOtherBlocks r1 r2 w w') :
    ((x, w) ∈ rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l ↔
      (x, w') ∈ rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l) := by
  have hset : rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l =
      (Finset.univ : Finset (rt.NewRootPairIndexExcl D r1 r2)).biUnion
        (fun p => if p.1.1 = p.2.1 then ∅ else
          rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1) := rfl
  rw [hset]
  constructor
  · intro hω
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
    by_cases hEq : p.1.1 = p.2.1
    · exfalso
      have hfalse : (x, w) ∈ (∅ : Finset (rt.Sample U)) := by simpa [hEq] using hp
      exact (Finset.notMem_empty _) hfalse
    · refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
      have hpPair : (x, w) ∈ rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1 := by
        simpa [hEq] using hp
      have hpPair' : (x, w') ∈ rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1 :=
        (rt.newRootPairCollisionEvent_sameOtherBlocks r1 r2 l x
          p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 h).mp hpPair
      simpa [hEq] using hpPair'
  · intro hω
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω
    by_cases hEq : p.1.1 = p.2.1
    · exfalso
      have hfalse : (x, w') ∈ (∅ : Finset (rt.Sample U)) := by simpa [hEq] using hp
      exact (Finset.notMem_empty _) hfalse
    · refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
      have hpPair : (x, w') ∈ rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1 := by
        simpa [hEq] using hp
      have hpPair' : (x, w) ∈ rt.newRootPairCollisionEvent D hDI l p.1.1 p.2.1 :=
        (rt.newRootPairCollisionEvent_sameOtherBlocks r1 r2 l x
          p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 h).mpr hpPair
      simpa [hEq] using hpPair'

lemma newRootLCollisionEventExcl_acceptMass_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootLCollisionEventExcl D hDI r1 r2 l) ≤
      (Fintype.card (rt.NewRootLIndex D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  refine le_trans (rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
    (rt.newRootLCollisionEventExcl_subset (D := D) (hDI := hDI) r1 r2 l)) ?_
  exact rt.newRootLCollision_acceptMass_le B hpos hE D hDI K h hsupp l x0 hx0
    hNr hn hAcc

lemma newRootOldCollisionEventExcl_acceptMass_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootOldCollisionEventExcl D hDI r1 r2 l) ≤
      (Fintype.card (rt.NewRootOldIndex (U := U) D) : ℝ) *
        (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  refine le_trans (rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
    (rt.newRootOldCollisionEventExcl_subset (D := D) (hDI := hDI) r1 r2 l)) ?_
  exact rt.newRootOldCollision_acceptMass_le B hpos hE D hDI K h hsupp l x0 hx0
    hNr hn hAcc

lemma newRootNewRootCollisionEventExcl_acceptMass_le {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l) ≤
      (Fintype.card (rt.NewRootPairIndex D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  refine le_trans (rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
    (rt.newRootNewRootCollisionEventExcl_subset (D := D) (hDI := hDI) r1 r2 l)) ?_
  exact rt.newRootNewRootCollision_acceptMass_le B hpos hE D hDI K h hsupp l x0 hx0
    hNr hn

lemma newRootLCollisionEventExcl_extendedAcceptedMass_eq {D : Finset V} {hDI : D ⊆ rt.I}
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
          rt.oldEventLift (rt.newRootLCollisionEventExcl D hDI r1 r2 l) Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩
          rt.newRootLCollisionEventExcl D hDI r1 r2 l) := by
  exact rt.extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn l rdata0
    (rt.newRootLCollisionEventExcl D hDI r1 r2 l)
    (fun x w w' h => rt.newRootLCollisionEventExcl_sameOtherBlocks r1 r2 l x h)

lemma newRootOldCollisionEventExcl_extendedAcceptedMass_eq {D : Finset V} {hDI : D ⊆ rt.I}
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
          rt.oldEventLift (rt.newRootOldCollisionEventExcl D hDI r1 r2 l) Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩
          rt.newRootOldCollisionEventExcl D hDI r1 r2 l) := by
  exact rt.extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn l rdata0
    (rt.newRootOldCollisionEventExcl D hDI r1 r2 l)
    (fun x w w' h => rt.newRootOldCollisionEventExcl_sameOtherBlocks r1 r2 l x h)

lemma newRootNewRootCollisionEventExcl_extendedAcceptedMass_eq {D : Finset V} {hDI : D ⊆ rt.I}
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
          rt.oldEventLift (rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l) Uset yI) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩
          rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l) := by
  exact rt.extendedAcceptedMass_liftedFiber_inter_event_eq_acceptedMass (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn l rdata0
    (rt.newRootNewRootCollisionEventExcl D hDI r1 r2 l)
    (fun x w w' h => rt.newRootNewRootCollisionEventExcl_sameOtherBlocks r1 r2 l x h)

end LeafRootedTree

end LeafCondition
