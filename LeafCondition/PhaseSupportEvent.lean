import LeafCondition.PhaseSupportMaximal
import LeafCondition.PhaseNewWeights

/-! # The acceptance-support event as a kernel-update event

These lemmas verify the support, injectivity, and determinacy hypotheses of
`newPhase_isPhase_of_unselected` for
`H = acceptanceEvent ∩ {X_{D'} = G}`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma mem_xAssignEvent_iff {D' : Finset V} (hD' : D' ⊆ rt.I)
    (G : (↥rt.R → U) → (↥D' → U)) {ω : rt.Sample U} :
    ω ∈ xAssignEvent rt D' hD' G ↔
      (fun d : ↥D' => ω.1 ⟨d.1, hD' d.2⟩) = G ω.2 := by
  simp [xAssignEvent]

lemma acceptanceEvent_subset_embeddingEvent
    {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ) (hU : Uset ∈ rt.components D)
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset) :
    rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ⊆
      rt.embeddingEvent B Uset yI := by
  intro s hs
  have hglob : rt.IsGlobalEmbedding B s.1 :=
    (rt.mem_acceptanceEvent (D := D) (hDI := hDI) (Uset := Uset) (B := B)
      (hpos := hpos) (hE := hE) (K := K) (h := h) (τ := τ) (ε := ε)
      (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB)
      (s := s)).mp hs |>.2.1
  exact (rt.mem_embeddingEvent (B := B) (Uset := Uset) (yI := yI) (s := s)).mpr hglob

lemma acceptanceEvent_phaseCoords_injective
    {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ) (hU : Uset ∈ rt.components D)
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    {D' : Finset V} (hD' : D' ⊆ rt.I)
    {s : rt.ExtSample U Uset yI}
    (hs : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB) :
    Function.Injective (rt.phaseCoords D' hD' s.1) :=
  let hglob := ((rt.mem_acceptanceEvent (D := D) (hDI := hDI) (Uset := Uset) (B := B)
    (hpos := hpos) (hE := hE) (K := K) (h := h) (τ := τ) (ε := ε)
    (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB)
    (s := s)).mp hs).2.1
  IsGlobalEmbedding.phaseCoords_injective (rt := rt) (B := B) (ω := s.1)
    (h := hglob) (D := D') (hDI := hD')

lemma supportEvent_subset_embeddingEvent
    {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ) (hU : Uset ∈ rt.components D)
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    {D' : Finset V} (hD' : D' ⊆ rt.I)
    (G : (↥rt.R → U) → (↥D' → U)) :
    (rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xAssignEvent rt D' hD' G)) ⊆
      rt.embeddingEvent B Uset yI :=
  Finset.inter_subset_left.trans
    (rt.acceptanceEvent_subset_embeddingEvent B hpos hE K h τ ε hU uI huU hyB)

lemma supportEvent_xAssign_det
    {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ) (hU : Uset ∈ rt.components D)
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    {D' : Finset V} (hD' : D' ⊆ rt.I)
    (G : (↥rt.R → U) → (↥D' → U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    {s t : rt.ExtSample U Uset yI}
    (hs : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        s.1 ∈ xAssignEvent rt D' hD' G))
    (ht : t ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        s.1 ∈ xAssignEvent rt D' hD' G))
    (hW : s.1.2 = t.1.2) (b : ↥(rt.Bset J)) :
    s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ =
      t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ := by
  classical
  have hsx : s.1 ∈ xAssignEvent rt D' hD' G := by
    have h := Finset.mem_filter.mp (Finset.mem_inter.mp hs).2
    exact h.2
  have htx : t.1 ∈ xAssignEvent rt D' hD' G := by
    have h := Finset.mem_filter.mp (Finset.mem_inter.mp ht).2
    exact h.2
  have hsfun : (fun d : ↥D' => s.1.1 ⟨d.1, hD' d.2⟩) = G s.1.2 :=
    (rt.mem_xAssignEvent_iff hD' G).mp hsx
  have htfun : (fun d : ↥D' => t.1.1 ⟨d.1, hD' d.2⟩) = G t.1.2 :=
    (rt.mem_xAssignEvent_iff hD' G).mp htx
  have hbD : b.1 ∈ D' := rt.component_Bset_subset_D hJ b.2
  have hsb : s.1.1 ⟨b.1, hD' hbD⟩ = G s.1.2 ⟨b.1, hbD⟩ :=
    congrFun hsfun ⟨b.1, hbD⟩
  have htb : t.1.1 ⟨b.1, hD' hbD⟩ = G t.1.2 ⟨b.1, hbD⟩ :=
    congrFun htfun ⟨b.1, hbD⟩
  have hsI : s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ = s.1.1 ⟨b.1, hD' hbD⟩ := by
    congr 1
  have htI : t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ = t.1.1 ⟨b.1, hD' hbD⟩ := by
    congr 1
  rw [hsI, htI, hsb, htb, hW]

end LeafRootedTree

end LeafCondition
