import LeafCondition.PhaseConditionalWeight
import LeafCondition.PhaseNewWeights

/-! # Accepted-measure local weights

The paper's kernel update uses the coin-augmented acceptance event.  Averaging
over the independent acceptance coins turns its conditional probability into
the conditional expectation of the acceptance weight
`1_H * acceptanceProduct`.  This file defines that local weight and proves its
basic bounds and the subatom projection.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The accepted weight of a support event `H`: the indicator of `H` times the
acceptance product of the old phase. -/
noncomputable def acceptedWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (yI : ↥rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (s : rt.ExtSample U Uset yI) : ℝ :=
  (if s ∈ H then 1 else 0) *
    rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1

lemma acceptedWeight_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (hsupp : rt.phaseSupport B D h)
    {Uset : Finset V} (yI : ↥rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (s : rt.ExtSample U Uset yI) :
    0 ≤ rt.acceptedWeight B hpos D hDI K h yI H s := by
  unfold acceptedWeight
  exact mul_nonneg (by split_ifs <;> norm_num)
    (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp
      (rt.phaseCoords D hDI s.1) s.1)

lemma acceptedWeight_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (hsupp : rt.phaseSupport B D h)
    {Uset : Finset V} (yI : ↥rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (s : rt.ExtSample U Uset yI) :
    rt.acceptedWeight B hpos D hDI K h yI H s ≤ 1 := by
  unfold acceptedWeight
  have hacc := rt.acceptanceProduct_le_one (D := D) (hDI := hDI) B hpos K h hsupp
    (rt.phaseCoords D hDI s.1) s.1
  by_cases hs : s ∈ H
  · simp only [if_pos hs, one_mul]
    exact hacc
  · simp [hs]

noncomputable def acceptedLocalWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI)) : rt.PhaseWeights U :=
  fun J xJ wJ xB => if hJ : J ∈ rt.components D' then
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).condExpect
      (rt.localEventExt Uset yI hJ xJ wJ xB)
      (rt.acceptedWeight B hpos D hDI K h yI H)
  else 0

lemma acceptedLocalWeight_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB := by
  unfold acceptedLocalWeight
  by_cases hJ : J ∈ rt.components D'
  · rw [dif_pos hJ]
    exact condExpect_nonneg _ _ (fun s =>
      rt.acceptedWeight_nonneg B hpos D hDI K h hphase.2.2.2.1 yI H s)
  · rw [dif_neg hJ]

lemma acceptedLocalWeight_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB ≤ 1 := by
  unfold acceptedLocalWeight
  by_cases hJ : J ∈ rt.components D'
  · rw [dif_pos hJ]
    exact condExpect_le_one_of_le_one _ _
      (fun s => rt.acceptedWeight_le_one B hpos D hDI K h hphase.2.2.2.1 yI H s)
  · rw [dif_neg hJ]
    norm_num

set_option maxHeartbeats 2000000 in
lemma acceptedLocalWeight_subatom_projection
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (hC : p'.map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (rt.localCoordExt Uset yI hJ))
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    p'.condExpect (rt.localEvent hJ wJ xB)
        (fun ω => rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).condExpect
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ rt.localEvent hJ wJ xB))
        (fun s => rt.acceptedWeight B hpos D hDI K h yI H s *
          (if rt.localX hJ s.1 v = a then 1 else 0)) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let C : rt.ExtSample U Uset yI →
      (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    rt.localCoordExt Uset yI hJ
  let C' : rt.Sample U →
      (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    rt.localCoordSample hJ
  let Sβ : Finset ((↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => c.2.1 = wJ ∧ c.2.2 = xB)
  let Aβ : Finset ((↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => c.1 v = a)
  let g : rt.ExtSample U Uset yI → ℝ :=
    rt.acceptedWeight B hpos D hDI K h yI H
  have hSe : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB) = coordPreimage C Sβ :=
    rt.localEventExtPreimage_eq_coordPreimage Uset yI hJ wJ xB
  have hSs : rt.localEvent hJ wJ xB = coordPreimage C' Sβ :=
    rt.localEvent_eq_coordPreimage hJ wJ xB
  have hfun : (fun ω : rt.Sample U =>
      rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
      = (fun ω : rt.Sample U =>
        p.condExpect (coordFiber C (C' ω)) g * (if C' ω ∈ Aβ then 1 else 0)) := by
    funext ω
    simp only [acceptedLocalWeight]
    rw [dif_pos hJ]
    rw [rt.localEventExt_eq_coordFiber Uset yI hJ]
    simp [C', Aβ, localCoordSample, p, C, g]
  have hR : (fun s : rt.ExtSample U Uset yI =>
      g s * (if rt.localX hJ s.1 v = a then 1 else 0))
      = (fun s : rt.ExtSample U Uset yI =>
        g s * (if C s ∈ Aβ then 1 else 0)) := by
    funext s
    have hcab : C s ∈ Aβ ↔ rt.localX hJ s.1 v = a := by
      simp [Aβ, C, localCoordExt, localCoordSample]
    by_cases h : C s ∈ Aβ
    · simp [h, hcab.mp h]
    · have h' : rt.localX hJ s.1 v ≠ a := fun hx => h (hcab.mpr hx)
      simp [h, h']
  rw [hfun, hSe, hSs, hR]
  exact condExpect_two_law_fiber_identity_weight p p' C C' (by simpa [p, C, C'] using hC)
    g Sβ Aβ

lemma acceptedLocalWeight_pos_support
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    {J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (hpos' : 0 < rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB) :
    rt.IsLocalEmbedding B xJ wJ xB := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  have hcond : 0 < p.condExpect (rt.localEventExt Uset yI hJ xJ wJ xB)
      (rt.acceptedWeight B hpos D hDI K h yI H) := by
    simpa [acceptedLocalWeight, hJ] using hpos'
  obtain ⟨s, hs, _, hgw⟩ := exists_mem_of_condExpect_pos p
    (rt.localEventExt Uset yI hJ xJ wJ xB) hcond
  have hsH : s ∈ H := by
    by_contra hsnot
    have hg := hgw
    unfold acceptedWeight at hg
    simp [hsnot] at hg
  have hs_local : s ∈ rt.localEventExt Uset yI hJ xJ wJ xB := hs
  have hglob : rt.IsGlobalEmbedding B s.1 := hH s hsH
  have hmem : s.1 ∈ rt.localEventFull hJ xJ wJ xB := by
    simpa [localEventExt] using hs_local
  have hloc : rt.IsLocalEmbedding B (rt.localX hJ s.1) (rt.localW J s.1)
      (rt.localB J s.1) := by
    change rt.IsLocalEmbedding B (fun v : ↥J => s.1.1 ⟨v.1, rt.component_subset_I hJ v.2⟩)
      (rt.localW J s.1) (rt.localB J s.1)
    exact LeafCondition.LeafRootedTree.IsGlobalEmbedding.isLocalEmbedding rt hglob
      (rt.component_subset_I hJ)
  have hmem' := hmem
  simp only [localEventFull, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
  have hxJ : rt.localX hJ s.1 = xJ := hmem'.2
  have hWB : rt.localW J s.1 = wJ ∧ rt.localB J s.1 = xB := by
    have hle := hmem'.1
    simp only [localEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hle
    exact hle
  simpa [hxJ, hWB.1, hWB.2] using hloc

set_option maxHeartbeats 2000000 in
lemma acceptedLocalWeight_condExpect_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (hC : p'.map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (rt.localCoordExt Uset yI hJ))
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    p'.condExpect (rt.localEvent hJ wJ xB)
        (fun ω => rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).condExpect
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ rt.localEvent hJ wJ xB))
        (fun s => rt.acceptedWeight B hpos D hDI K h yI H s) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let C : rt.ExtSample U Uset yI →
      (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    rt.localCoordExt Uset yI hJ
  let C' : rt.Sample U →
      (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    rt.localCoordSample hJ
  let Sβ : Finset ((↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => c.2.1 = wJ ∧ c.2.2 = xB)
  let g : rt.ExtSample U Uset yI → ℝ :=
    rt.acceptedWeight B hpos D hDI K h yI H
  have hSe : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB) = coordPreimage C Sβ :=
    rt.localEventExtPreimage_eq_coordPreimage Uset yI hJ wJ xB
  have hSs : rt.localEvent hJ wJ xB = coordPreimage C' Sβ :=
    rt.localEvent_eq_coordPreimage hJ wJ xB
  have hfun : (fun ω : rt.Sample U =>
      rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = (fun ω : rt.Sample U => p.condExpect (coordFiber C (C' ω)) g) := by
    funext ω
    simp only [acceptedLocalWeight]
    rw [dif_pos hJ]
    rw [rt.localEventExt_eq_coordFiber Uset yI hJ]
    rfl
  have h := condExpect_two_law_fiber_identity_weight p p' C C' (by simpa [p, C, C'] using hC)
    g Sβ Finset.univ
  rw [hfun, hSe, hSs]
  simpa [C, C', Sβ, p, g] using h

noncomputable def acceptedLocalCondAtom
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) : ℝ :=
  (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).condExpect
    (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB))
    (fun s => rt.acceptedWeight B hpos D hDI K h yI H s *
      (if rt.localX hJ s.1 v = a then 1 else 0))

lemma acceptedLocalCondAtom_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    0 ≤ rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ wJ xB v a := by
  unfold acceptedLocalCondAtom
  exact condExpect_nonneg _ _ (fun s => by
    by_cases hx : rt.localX hJ s.1 v = a
    · simpa [hx] using rt.acceptedWeight_nonneg B hpos D hDI K h hphase.2.2.2.1 yI H s
    · simp [hx])

lemma exists_argmax_acceptedLocalCondAtom
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) (v : ↥J) :
    ∃ a0 : U, ∀ a : U,
      rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ wJ xB v a
        ≤ rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ wJ xB v a0 := by
  classical
  have hUpos : 0 < Fintype.card U := by
    simpa [BipartiteHost.n] using hn
  haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
  obtain ⟨a0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset U)
    (fun a : U => rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v a) Finset.univ_nonempty
  exact ⟨a0, fun a => hmax a (Finset.mem_univ a)⟩

lemma exists_argmax_acceptedLocalCondAtom_representable
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (hDet : ∀ s ∈ H, ∀ t ∈ H, s.1.2 = t.1.2 → ∀ b : ↥(rt.Bset J),
      s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ = t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩)
    (v : ↥J) :
    ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
      q s.1.2 =
        (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) v).choose := by
  classical
  refine ⟨fun W => (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn D' H hJ (rt.restrictW W J)
    (rt.localBValue B hn Uset yI D' H hJ W) v).choose, ?_⟩
  intro s hs
  dsimp only
  have hw : rt.restrictW s.1.2 J = rt.localW J s.1 := rfl
  have hb := rt.localBValue_eq_localB B hn Uset yI D' H hJ hDet hs
  rw [hw, hb]

noncomputable def acceptedLocalT
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) : ℝ :=
  Finset.sup' (Finset.univ : Finset (↥J × U))
    (by
      have hUpos : 0 < Fintype.card U := by
        simpa [BipartiteHost.n] using hn
      haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
      obtain ⟨v, hv⟩ := rt.component_nonempty hJ
      haveI : Nonempty ↥J := ⟨⟨v, hv⟩⟩
      exact Finset.univ_nonempty)
    (fun p => rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB p.1 p.2)

lemma acceptedLocalT_le_condAtomMaxSum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn D' H hJ wJ xB
      ≤ ∑ v : ↥J, rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v
          ((rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v).choose) := by
  classical
  unfold acceptedLocalT
  apply Finset.sup'_le
  intro p hp
  have hmax := (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB p.1).choose_spec p.2
  refine le_trans hmax ?_
  have hnonneg : ∀ v : ↥J,
      0 ≤ rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v
        ((rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v).choose) := by
    intro v
    exact rt.acceptedLocalCondAtom_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI
      yI huU hyB r1 r2 hn D' H hJ wJ xB v _
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun v : ↥J => rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v
      ((rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v).choose))
    (fun v _ => hnonneg v) (Finset.mem_univ p.1)

set_option maxHeartbeats 2000000 in
lemma accepted_sum_condAtom_eq_expect
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (v : ↥J) :
    (∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (rt.localW J s.1, rt.localB J s.1) = z)) *
        rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v
          ((rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v).choose))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.localX hJ s.1 v =
              (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' H hJ
                (rt.localW J s.1) (rt.localB J s.1) v).choose
             then 1 else 0)) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let W : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let Fz : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) →
      Finset (rt.ExtSample U Uset yI) :=
    fun z => Finset.univ.filter (fun s => W s = z)
  let argmax : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → U :=
    fun z => (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v).choose
  let g : rt.ExtSample U Uset yI → ℝ :=
    rt.acceptedWeight B hpos D hDI K h yI H
  have hfiber : ∀ z, Fz z = Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ z.1 z.2) := by
    intro z
    ext s
    unfold localEvent
    simp [Fz, W, Prod.ext_iff]
  have hterm : ∀ z, p.prob (Fz z) *
      rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ z.1 z.2 v (argmax z) =
      p.expect (fun s : rt.ExtSample U Uset yI =>
        if s ∈ Fz z then g s *
          (if rt.localX hJ s.1 v = argmax z then 1 else 0) else 0) := by
    intro z
    unfold acceptedLocalCondAtom
    rw [← hfiber z]
    rw [prob_mul_condExpect p (Fz z)
      (fun s : rt.ExtSample U Uset yI => g s *
        (if rt.localX hJ s.1 v = argmax z then 1 else 0))]
    exact (FinProb.expect_indicator p (Fz z)
      (fun s : rt.ExtSample U Uset yI => g s *
        (if rt.localX hJ s.1 v = argmax z then 1 else 0))).symm
  have hsum : (∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
      p.prob (Fz z) *
        rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v (argmax z)) =
      ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
        p.expect (fun s : rt.ExtSample U Uset yI =>
          if s ∈ Fz z then g s *
            (if rt.localX hJ s.1 v = argmax z then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro z _
    exact hterm z
  rw [hsum]
  unfold FinProb.expect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (W s)]
  · have hs : s ∈ Fz (W s) := by simp [Fz]
    simp [p, g, hs, argmax]
  · intro z _ hz
    have hs : s ∉ Fz z := by
      intro h
      exact hz (by simpa [Fz, eq_comm] using h)
    simp [hs]
  · intro h
    exact False.elim (h (Finset.mem_univ (W s)))

set_option maxHeartbeats 2000000 in
lemma acceptedLocalT_expect_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (η : ℝ)
    (hUnsel : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.localX hJ s.1 v = q s.1.2 then 1 else 0)) ≤ η)
    (hArg : ∀ (v : ↥J), ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
      q s.1.2 =
        (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H hJ
          (rt.localW J s.1) (rt.localB J s.1) v).choose) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
      (fun s : rt.ExtSample U Uset yI =>
        rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1))
      ≤ (Fintype.card ↥J : ℝ) * η := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let g : rt.ExtSample U Uset yI → ℝ :=
    rt.acceptedWeight B hpos D hDI K h yI H
  let W : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let t : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun z => rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ z.1 z.2
  let argmax : (v : ↥J) → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → U :=
    fun v z => (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v).choose
  have hArgExp : ∀ v : ↥J,
      p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if rt.localX hJ s.1 v = argmax v (W s) then 1 else 0)) =
      p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if rt.localX hJ s.1 v = (Classical.choose (hArg v)) s.1.2 then 1 else 0)) := by
    intro v
    unfold FinProb.expect
    apply Finset.sum_congr rfl
    intro s _
    change p.mass s * (g s *
        (if rt.localX hJ s.1 v = argmax v (W s) then 1 else 0)) =
      p.mass s * (g s *
        (if rt.localX hJ s.1 v = (Classical.choose (hArg v)) s.1.2 then 1 else 0))
    by_cases hs : s ∈ H
    · have hq := Classical.choose_spec (hArg v) s hs
      have hq' : (Classical.choose (hArg v)) s.1.2 = argmax v (W s) := by
        simpa [argmax, W] using hq
      rw [hq']
    · have hg0 : g s = 0 := by
        unfold g acceptedWeight
        simp [hs]
      simp [hg0]
  calc
    p.expect (fun s : rt.ExtSample U Uset yI => t (W s))
        = ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
            p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI => W s = z)) * t z := by
          exact FinProb.expect_eq_sum_fiber p W t
    _ ≤ ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI => W s = z)) *
            ∑ v : ↥J,
              rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                huU hyB r1 r2 hn D' H hJ z.1 z.2 v (argmax v z) := by
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left
            (rt.acceptedLocalT_le_condAtomMaxSum B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2) (p.prob_nonneg _)
    _ = ∑ v : ↥J, ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI => W s = z)) *
            rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H hJ z.1 z.2 v (argmax v z) := by
          apply Eq.trans _ Finset.sum_comm
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]
    _ = ∑ v : ↥J,
          p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if rt.localX hJ s.1 v = argmax v (W s) then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro v _
          have hsum := rt.accepted_sum_condAtom_eq_expect B hpos hE D hDI K h δ τ c0
            hphase hU uI yI huU hyB r1 r2 hn D' H hJ v
          simpa [p, g, W, argmax] using hsum
    _ = ∑ v : ↥J,
          p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if rt.localX hJ s.1 v = (Classical.choose (hArg v)) s.1.2 then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro v _
          exact hArgExp v
    _ ≤ ∑ v : ↥J, η := by
          apply Finset.sum_le_sum
          intro v _
          exact hUnsel v (Classical.choose (hArg v))
    _ = (Fintype.card ↥J : ℝ) * η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma acceptedLocalT_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn D' H hJ wJ xB := by
  classical
  unfold acceptedLocalT
  have hUpos : 0 < Fintype.card U := by
    simpa [BipartiteHost.n] using hn
  haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
  obtain ⟨v, hv⟩ := rt.component_nonempty hJ
  haveI : Nonempty ↥J := ⟨⟨v, hv⟩⟩
  have hne : (Finset.univ : Finset (↥J × U)).Nonempty := Finset.univ_nonempty
  obtain ⟨p, hp⟩ := hne
  have hle : rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB p.1 p.2 ≤
      rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn D' H hJ wJ xB := by
    exact Finset.le_sup' (s := Finset.univ)
      (f := fun p : ↥J × U => rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB p.1 p.2)
      (b := p) (by simp)
  exact le_trans (rt.acceptedLocalCondAtom_nonneg B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB p.1 p.2) hle

lemma acceptedLocalT_gt_prob_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (η δ' : ℝ)
    (hUnsel : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.localX hJ s.1 v = q s.1.2 then 1 else 0)) ≤ η)
    (hArg : ∀ (v : ↥J), ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
      q s.1.2 =
        (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H hJ
          (rt.localW J s.1) (rt.localB J s.1) v).choose)
    (hδ' : 0 < δ') :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
      (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
      ≤ (Fintype.card ↥J : ℝ) * η / δ' := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let f : rt.ExtSample U Uset yI → ℝ :=
    fun s => rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1)
  have hmarkov := FinProb.prob_gt_le_expect_div p (f := f)
    (fun s => rt.acceptedLocalT_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1)) hδ'
  calc
    p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI => f s > δ'))
        ≤ p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI => δ' ≤ f s)) := by
          apply FinProb.prob_mono p
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          linarith
    _ ≤ p.expect f / δ' := hmarkov
    _ ≤ ((Fintype.card ↥J : ℝ) * η) / δ' := by
          apply div_le_div_of_nonneg_right
          · exact rt.acceptedLocalT_expect_le B hpos hE D hDI K h δ τ c0 hphase hU uI
              yI huU hyB r1 r2 hn D' H hJ η hUnsel hArg
          · exact le_of_lt hδ'

end LeafRootedTree

end LeafCondition
