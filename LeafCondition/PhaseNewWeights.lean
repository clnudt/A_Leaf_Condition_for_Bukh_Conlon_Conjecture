import LeafCondition.KernelUpdateSelected

/-!
# New local weights for the kernel update

This file defines the new local weights `h'_J` of Lemma 3.11 as conditional
probabilities of an event `H` under the extended law, given the full local
data `(X_J, W_J, X_{B_J})`, and proves the basic range and support properties.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

/-- If a conditional probability is positive, then its conditioning event
meets the target event in a positive-mass atom. -/
lemma exists_mem_inter_of_condProb_pos {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) (h : 0 < condProb p s t) :
    ∃ a ∈ s ∩ t, 0 < p.mass a := by
  classical
  have hnum : 0 < p.prob (s ∩ t) := by
    by_cases hs : p.prob s = 0
    · exfalso
      have hzero : (0 : ℝ) < 0 := by simpa [condProb, hs] using h
      exact (lt_irrefl (0 : ℝ)) hzero
    · by_contra hnot
      have h0 : p.prob (s ∩ t) = 0 :=
        le_antisymm (le_of_not_gt hnot) (p.prob_nonneg _)
      have hzero : (0 : ℝ) < 0 := by simpa [condProb, h0] using h
      exact (lt_irrefl (0 : ℝ)) hzero
  by_contra hex
  push_neg at hex
  have hle : p.prob (s ∩ t) ≤ 0 := by
    unfold FinProb.prob
    refine Finset.sum_nonpos ?_
    intro a ha
    exact hex a ha
  linarith

/-- A conditional probability is at most one. -/
lemma condProb_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) : condProb p s t ≤ 1 := by
  classical
  unfold condProb
  by_cases hs : p.prob s = 0
  · simp [hs]
  · have hpos : 0 < p.prob s :=
      lt_of_le_of_ne (p.prob_nonneg s) (Ne.symm hs)
    have hle : p.prob (s ∩ t) ≤ p.prob s :=
      p.prob_mono (Finset.inter_subset_left)
    rw [div_le_one hpos]
    exact hle

/-- Preimage of a finite set under a map, as a finite set. -/
noncomputable def coordPreimage {α β : Type*} [Fintype α] [DecidableEq β]
    (C : α → β) (T : Finset β) : Finset α :=
  Finset.univ.filter (fun a => C a ∈ T)

/-- Fiber of a map over a point. -/
noncomputable def coordFiber {α β : Type*} [Fintype α] [DecidableEq β]
    (C : α → β) (c : β) : Finset α :=
  Finset.univ.filter (fun a => C a = c)

lemma mem_coordPreimage {α β : Type*} [Fintype α] [DecidableEq β]
    (C : α → β) (T : Finset β) (a : α) :
    a ∈ coordPreimage C T ↔ C a ∈ T := by
  simp [coordPreimage]

lemma mem_coordFiber {α β : Type*} [Fintype α] [DecidableEq β]
    (C : α → β) (c : β) (a : α) :
    a ∈ coordFiber C c ↔ C a = c := by
  simp [coordFiber]

/-- The pushforward-level tower identity for a single law: the conditional
expectation of `P(H | fiber)` against the fiber coordinate equals
`P(H ∩ A | S)` when `S` and `A` are preimages under the coordinate map. -/
lemma condExpect_map_fiber_identity {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (C : α → β) (H : Finset α)
    (Sβ Aβ : Finset β) :
    (p.map C).condExpect Sβ
      (fun c => condProb p (coordFiber C c) H * (if c ∈ Aβ then 1 else 0))
    = condProb p (coordPreimage C Sβ) (H ∩ coordPreimage C Aβ) := by
  classical
  let S := coordPreimage C Sβ
  let A := coordPreimage C Aβ
  let T := Sβ ∩ Aβ
  let q := p.map C
  by_cases hS : p.prob S = 0
  · have hqS : q.prob Sβ = 0 := by
      show (p.map C).prob Sβ = 0
      rw [FinProb.prob_map]
      exact hS
    rw [FinProb.condExpect_eq_zero_of_prob_eq_zero q Sβ _ hqS]
    simp [condProb, hS, S]
  · have hqprob : q.prob Sβ = p.prob S := by
      show (p.map C).prob Sβ = p.prob S
      exact FinProb.prob_map p C Sβ
    have hqmass : ∀ c : β, q.mass c = p.prob (coordFiber C c) := by
      intro c
      show (p.map C).mass c = p.prob (coordFiber C c)
      rw [FinProb.map_apply, FinProb.prob]
      simp [coordFiber, Finset.sum_filter]
    have hfilter : (∑ c ∈ Sβ,
        p.prob (coordFiber C c ∩ H) * (if c ∈ Aβ then 1 else 0))
        = ∑ c ∈ T, p.prob (coordFiber C c ∩ H) := by
      have hiter : (∑ c ∈ Sβ,
          p.prob (coordFiber C c ∩ H) * (if c ∈ Aβ then 1 else 0))
          = ∑ c ∈ Sβ,
            if c ∈ Aβ then p.prob (coordFiber C c ∩ H) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ∈ Aβ <;> simp [hc]
      rw [hiter, ← Finset.sum_filter]
      have hfilterSet : Sβ.filter (fun c => c ∈ Aβ) = T := by
        ext c
        simp [T, Finset.mem_inter]
      rw [hfilterSet]
    have hsub : ∀ c, c ∈ T → coordFiber C c ⊆ coordPreimage C T := by
      intro c hc a ha
      have hCa : C a = c := (mem_coordFiber C c a).mp ha
      exact (mem_coordPreimage C T a).mpr (by simpa [hCa] using hc)
    have hempty : ∀ c, c ∉ T →
        (H ∩ coordPreimage C T) ∩ coordFiber C c = ∅ := by
      intro c hc
      ext a
      constructor
      · intro ha
        have hpre : a ∈ coordPreimage C T :=
          (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
        have hfib : a ∈ coordFiber C c := (Finset.mem_inter.mp ha).2
        have hcT : c ∈ T := by
          have hCa : C a = c := (mem_coordFiber C c a).mp hfib
          have hCaT : C a ∈ T := (mem_coordPreimage C T a).mp hpre
          simpa [hCa] using hCaT
        exact False.elim (hc hcT)
      · intro ha
        exact False.elim ((Finset.notMem_empty a) ha)
    have hpart := prob_eq_sum_prob_fiber p (H ∩ coordPreimage C T) C
    have hTsum : (∑ c ∈ T, p.prob (coordFiber C c ∩ H))
        = p.prob (H ∩ coordPreimage C T) := by
      rw [hpart]
      calc
        (∑ c ∈ T, p.prob (coordFiber C c ∩ H))
            = ∑ c ∈ T, p.prob ((H ∩ coordPreimage C T) ∩ coordFiber C c) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                congr 1
                ext a
                constructor
                · intro ha
                  have hfib : a ∈ coordFiber C c := (Finset.mem_inter.mp ha).1
                  have hH : a ∈ H := (Finset.mem_inter.mp ha).2
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_inter.mpr ⟨hH, hsub c hc hfib⟩, hfib⟩
                · intro ha
                  have hfib : a ∈ coordFiber C c := (Finset.mem_inter.mp ha).2
                  have hH : a ∈ H := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
                  exact Finset.mem_inter.mpr ⟨hfib, hH⟩
        _ = ∑ c : β, p.prob ((H ∩ coordPreimage C T) ∩ coordFiber C c) := by
                refine Finset.sum_subset (by simp) ?_
                intro c _ hcT
                simp [hempty c hcT]
    have hnum : (∑ c ∈ Sβ, q.mass c *
        (condProb p (coordFiber C c) H * (if c ∈ Aβ then 1 else 0)))
        = p.prob (H ∩ A ∩ S) := by
      calc
        (∑ c ∈ Sβ, q.mass c *
            (condProb p (coordFiber C c) H * (if c ∈ Aβ then 1 else 0)))
            = ∑ c ∈ Sβ, p.prob (coordFiber C c ∩ H) *
                (if c ∈ Aβ then 1 else 0) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [hqmass c]
                have hmul : p.prob (coordFiber C c) *
                    condProb p (coordFiber C c) H =
                    p.prob (coordFiber C c ∩ H) := by
                  exact (prob_inter_eq_prob_mul_condProb p (coordFiber C c) H).symm
                rw [← mul_assoc, hmul]
        _ = ∑ c ∈ T, p.prob (coordFiber C c ∩ H) := hfilter
        _ = p.prob (H ∩ coordPreimage C T) := hTsum
        _ = p.prob (H ∩ A ∩ S) := by
                apply congrArg p.prob
                ext a
                simp only [A, S, T, mem_coordPreimage, Finset.mem_inter]
                tauto
    unfold FinProb.condExpect
    rw [hnum, hqprob]
    unfold condProb
    have hset : H ∩ A ∩ S = S ∩ (H ∩ A) := by
      ext a
      simp only [Finset.mem_inter]
      tauto
    rw [hset]

/-- The two-law tower identity: if two laws have the same pushforward under
their local-coordinate maps, then the conditional expectation of the old
conditional probability against the local coordinate equals the old joint
conditional probability. -/
lemma condExpect_two_law_fiber_identity {α α' β : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β]
    (p : FinProb α) (p' : FinProb α') (C : α → β) (C' : α' → β)
    (hC : p'.map C' = p.map C) (H : Finset α) (Sβ Aβ : Finset β) :
    p'.condExpect (coordPreimage C' Sβ)
      (fun a' => condProb p (coordFiber C (C' a')) H *
        (if C' a' ∈ Aβ then 1 else 0))
    = condProb p (coordPreimage C Sβ) (H ∩ coordPreimage C Aβ) := by
  classical
  have h1 := FinProb.condExpect_map_preimage p' C' Sβ
    (fun c => condProb p (coordFiber C c) H * (if c ∈ Aβ then 1 else 0))
  change p'.condExpect (Finset.univ.filter (fun a' => C' a' ∈ Sβ))
      (fun a' => condProb p (coordFiber C (C' a')) H *
        (if C' a' ∈ Aβ then 1 else 0)) = _
  rw [h1, hC]
  exact condExpect_map_fiber_identity p C H Sβ Aβ

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The full local condition `(X_J, W_J, X_{B_J}) = (x_J, w_J, x_B)` on a
phase sample. -/
noncomputable def localEventFull {D' J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω =>
    ω ∈ rt.localEvent hJ wJ xB ∧ rt.localX hJ ω = xJ)

/-- Preimage of the full local condition in the extended sample. -/
noncomputable def localEventExt (Uset : Finset V) (yI : ↥rt.I)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s => s.1 ∈ rt.localEventFull hJ xJ wJ xB)

/-- Local coordinates `(X_J, W_J, X_{B_J})` of a phase sample. -/
noncomputable def localCoordSample {D' J : Finset V} (hJ : J ∈ rt.components D')
    (ω : rt.Sample U) :
    (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
  (rt.localX hJ ω, rt.localW J ω, rt.localB J ω)

/-- Local coordinates of an extended phase sample. -/
noncomputable def localCoordExt (Uset : Finset V) (yI : ↥rt.I)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (s : rt.ExtSample U Uset yI) :
    (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
  rt.localCoordSample hJ s.1

lemma localEventExt_eq_coordFiber (Uset : Finset V) (yI : ↥rt.I)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.localEventExt Uset yI hJ xJ wJ xB =
      coordFiber (rt.localCoordExt Uset yI hJ) (xJ, wJ, xB) := by
  ext s
  simp [localEventExt, localEventFull, coordFiber, localCoordExt, localCoordSample,
    localEvent]
  tauto

lemma localEvent_eq_coordPreimage {D' J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.localEvent hJ wJ xB =
      coordPreimage (rt.localCoordSample hJ)
        (Finset.univ.filter (fun c => c.2.1 = wJ ∧ c.2.2 = xB)) := by
  ext ω
  simp [localEvent, coordPreimage, localCoordSample]

lemma eventLocalX_eq_coordPreimage {D' J : Finset V} (hJ : J ∈ rt.components D')
    (v : ↥J) (a : U) :
    Finset.univ.filter (fun ω : rt.Sample U => rt.localX hJ ω v = a) =
      coordPreimage (rt.localCoordSample hJ)
        (Finset.univ.filter (fun c => c.1 v = a)) := by
  ext ω
  simp [coordPreimage, localCoordSample]

lemma localEventExtPreimage_eq_coordPreimage (Uset : Finset V) (yI : ↥rt.I)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        s.1 ∈ rt.localEvent hJ wJ xB) =
      coordPreimage (rt.localCoordExt Uset yI hJ)
        (Finset.univ.filter (fun c => c.2.1 = wJ ∧ c.2.2 = xB)) := by
  ext s
  simp [coordPreimage, localCoordExt, localCoordSample, localEvent]

lemma eventLocalXExt_eq_coordPreimage (Uset : Finset V) (yI : ↥rt.I)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (v : ↥J) (a : U) :
    Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.localX hJ s.1 v = a) =
      coordPreimage (rt.localCoordExt Uset yI hJ)
        (Finset.univ.filter (fun c => c.1 v = a)) := by
  ext s
  simp [coordPreimage, localCoordExt, localCoordSample]

lemma localCoord_extendedKernelLaw_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) (J : Finset V) (hJ : J ∈ rt.components D') :
    ((rt.rootLaw B hpos D'
        (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' J) x).map (fun w => (x, w))).map
        (rt.localCoordSample hJ)
      =
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map (rt.localCoordExt Uset yI hJ) := by
  classical
  let Ksel : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J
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
  have hL : ((rt.rootLaw B hpos D' Ksel x).map (fun w => (x, w))).map
        (rt.localCoordSample hJ)
      = ((rt.rootLaw B hpos D' Ksel x).map (rt.restrictRset (rt.I \ D'))).map gx := by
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
    (rt.extendedKernelLaw_map_restrictRset_eq_newRootKernelSelected
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
      hD' hDR hUsubJ0 hyJ0 hr1 hr2 x)).symm

lemma innerPhaseLaw_localCoord_extendedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D') :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).map (rt.localCoordSample hJ)
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map (rt.localCoordExt Uset yI hJ) := by
  classical
  unfold innerPhaseLaw phaseLaw
  rw [FinProb.map_bind]
  rw [rt.extendedLaw_eq_bind_extendedKernelLaw]
  rw [FinProb.map_bind]
  refine FinProb.bind_congr _ _ _ fun x => ?_
  exact rt.localCoord_extendedKernelLaw_eq B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 x J hJ

lemma innerPhaseLaw_condCoord_eq_extendedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D') :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).map
        (fun ω => (rt.localW J ω, rt.localB J ω))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (rt.localW J s.1, rt.localB J s.1)) := by
  classical
  let π : (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) →
      (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun c => (c.2.1, c.2.2)
  have h := rt.innerPhaseLaw_localCoord_extendedLaw B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ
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

lemma innerPhaseLaw_expect_condCoord_eq_extendedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D')
    (F : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).expect
        (fun ω => F (rt.localW J ω, rt.localB J ω))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          F (rt.localW J s.1, rt.localB J s.1)) := by
  classical
  have h := congrArg (fun q => q.expect F)
    (rt.innerPhaseLaw_condCoord_eq_extendedLaw B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ)
  rw [FinProb.expect_map, FinProb.expect_map] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma innerPhaseLaw_prob_condCoord_eq_extendedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (J : Finset V) (hJ : J ∈ rt.components D')
    (S : Finset ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U))) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          (rt.localW J ω, rt.localB J ω) ∈ S))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (rt.localW J s.1, rt.localB J s.1) ∈ S)) := by
  classical
  have heq := rt.innerPhaseLaw_expect_condCoord_eq_extendedLaw B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ
    (fun z => if z ∈ S then 1 else 0)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let Wext : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  have h1 := FinProb.expect_indicator_comp
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)) W S
  have h2 := FinProb.expect_indicator_comp
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn)
    Wext S
  rw [h1, h2] at heq
  exact heq

lemma innerPhaseLaw_map_phaseCoords_eq_extendedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).map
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
  let Ksel : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J
  let Gx : (↥(rt.Rset (rt.I \ D')) → U) →
      (↥D' ⊕ ↥(rt.Rset (rt.I \ D')) → U) :=
    fun u => Sum.elim (fun d : ↥D' => x ⟨d.1, (hD'.trans hDI) d.2⟩) u
  have hL : ((rt.rootLaw B hpos D' Ksel x).map (fun w => (x, w))).map
        (rt.phaseCoords D' (hD'.trans hDI))
      = ((rt.rootLaw B hpos D' Ksel x).map (rt.restrictRset (rt.I \ D'))).map Gx := by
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
    (rt.extendedKernelLaw_map_restrictRset_eq_newRootKernelSelected
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
      hD' hDR hUsubJ0 hyJ0 hr1 hr2 x)).symm

/-- The new local weight, defined as the conditional probability of `H` given
the full local data. -/
noncomputable def newLocalWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI)) :
    rt.PhaseWeights U :=
  fun J xJ wJ xB =>
    if hJ : J ∈ rt.components D' then
      condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn) (rt.localEventExt Uset yI hJ xJ wJ xB) H
    else 0

lemma newLocalWeight_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB := by
  classical
  by_cases hJ : J ∈ rt.components D'
  · simp only [newLocalWeight]
    rw [dif_pos hJ]
    exact condProb_nonneg _ _ _
  · simp only [newLocalWeight]
    rw [dif_neg hJ]

lemma newLocalWeight_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB ≤ 1 := by
  classical
  by_cases hJ : J ∈ rt.components D'
  · simp only [newLocalWeight]
    rw [dif_pos hJ]
    exact condProb_le_one _ _ _
  · simp only [newLocalWeight]
    rw [dif_neg hJ]
    norm_num

/-- If `H` consists of global embeddings, then a positive new local weight
forces the local data to be a local embedding. -/
lemma newLocalWeight_pos_support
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
    (hpos' : 0 < rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB) :
    rt.IsLocalEmbedding B xJ wJ xB := by
  classical
  have hcond : 0 < condProb
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn)
      (rt.localEventExt Uset yI hJ xJ wJ xB) H := by
    simpa [newLocalWeight, hJ] using hpos'
  obtain ⟨s, hs, _⟩ := exists_mem_inter_of_condProb_pos _ _ _ hcond
  have hs_local : s ∈ rt.localEventExt Uset yI hJ xJ wJ xB :=
    (Finset.mem_inter.mp hs).1
  have hs_H : s ∈ H := (Finset.mem_inter.mp hs).2
  have hglob : rt.IsGlobalEmbedding B s.1 := hH s hs_H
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

/-- The subatom projection identity for the new local weight: under equal
pushforwards of the local coordinates, the conditional expectation of
`newLocalWeight` against `X_v = a` equals the old joint conditional
probability. -/
lemma newLocalWeight_subatom_projection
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
        (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
      = condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB))
          (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.localX hJ s.1 v = a)) := by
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
  have hSe : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB) = coordPreimage C Sβ :=
    rt.localEventExtPreimage_eq_coordPreimage Uset yI hJ wJ xB
  have hAe : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      rt.localX hJ s.1 v = a) = coordPreimage C Aβ :=
    rt.eventLocalXExt_eq_coordPreimage Uset yI hJ v a
  have hSs : rt.localEvent hJ wJ xB = coordPreimage C' Sβ :=
    rt.localEvent_eq_coordPreimage hJ wJ xB
  have hfun : (fun ω : rt.Sample U =>
      rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
      = (fun ω : rt.Sample U =>
        condProb p (coordFiber C (C' ω)) H *
          (if C' ω ∈ Aβ then 1 else 0)) := by
    funext ω
    simp only [newLocalWeight]
    rw [dif_pos hJ]
    rw [rt.localEventExt_eq_coordFiber Uset yI hJ]
    simp [C', Aβ, localCoordSample, p, C]
  rw [hfun, hSe, hAe, hSs]
  exact condExpect_two_law_fiber_identity p p' C C' hC H Sβ Aβ

lemma newLocalWeight_condExpect_eq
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
        (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB)) H := by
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
  have hSe : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB) = coordPreimage C Sβ :=
    rt.localEventExtPreimage_eq_coordPreimage Uset yI hJ wJ xB
  have hSs : rt.localEvent hJ wJ xB = coordPreimage C' Sβ :=
    rt.localEvent_eq_coordPreimage hJ wJ xB
  have hfun : (fun ω : rt.Sample U =>
      rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = (fun ω : rt.Sample U => condProb p (coordFiber C (C' ω)) H) := by
    funext ω
    simp only [newLocalWeight]
    rw [dif_pos hJ]
    rw [rt.localEventExt_eq_coordFiber Uset yI hJ]
    rfl
  rw [hfun, hSe, hSs]
  simpa [coordPreimage] using
    condExpect_two_law_fiber_identity p p' C C' hC H Sβ Finset.univ

lemma newLocalWeight_subatom_projection_newPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
      = condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB))
          (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.localX hJ s.1 v = a)) := by
  exact rt.newLocalWeight_subatom_projection B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J))
    hJ
    (rt.innerPhaseLaw_localCoord_extendedLaw B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ)
    wJ xB v a

lemma newLocalWeight_condExpect_eq_newPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB)) H := by
  exact rt.newLocalWeight_condExpect_eq B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J))
    hJ
    (rt.innerPhaseLaw_localCoord_extendedLaw B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ)
    wJ xB

/-- The conditional expectation of `newLocalWeight` against the atom
`X_v = a`, given `W_J = w_J` and `X_{B_J} = x_B`. -/
noncomputable def newLocalAtomExpectation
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) : ℝ :=
  p'.condExpect (rt.localEvent hJ wJ xB)
    (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
      (if rt.localX hJ ω v = a then 1 else 0))

lemma newLocalAtomExpectation_nonneg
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    0 ≤ rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H p' hJ wJ xB v a := by
  classical
  unfold newLocalAtomExpectation
  apply condExpect_nonneg
  intro ω
  refine mul_nonneg ?_ ?_
  · exact rt.newLocalWeight_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)
  · split_ifs <;> norm_num

/-- The conditional atom of `H` under the extended law, given `W_J = w_J` and
`X_{B_J} = x_B`, intersected with `X_v = a`. -/
noncomputable def newLocalCondAtom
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
  condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB))
    (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      rt.localX hJ s.1 v = a))

lemma newLocalAtomExpectation_newPhase_eq_condAtom
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J))
        hJ wJ xB v a
      =
      rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v a := by
  exact rt.newLocalWeight_subatom_projection_newPhase B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H hJ
    wJ xB v a

/-- The truncation parameter `t_J(w_J, x_B)`, the maximum of the atom
conditional expectations over `v ∈ J` and `a ∈ U`. -/
noncomputable def newLocalT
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) : ℝ :=
  Finset.sup' (Finset.univ : Finset (↥J × U))
    (by
      have hUpos : 0 < Fintype.card U := by
        simpa [BipartiteHost.n] using hn
      haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
      obtain ⟨v, hv⟩ := rt.component_nonempty hJ
      haveI : Nonempty ↥J := ⟨⟨v, hv⟩⟩
      exact Finset.univ_nonempty)
    (fun p => rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB p.1 p.2)

lemma newLocalT_nonneg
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn D' H p' hJ wJ xB := by
  classical
  unfold newLocalT
  have hUpos : 0 < Fintype.card U := by
    simpa [BipartiteHost.n] using hn
  haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
  obtain ⟨v, hv⟩ := rt.component_nonempty hJ
  haveI : Nonempty ↥J := ⟨⟨v, hv⟩⟩
  have hne : (Finset.univ : Finset (↥J × U)).Nonempty := Finset.univ_nonempty
  obtain ⟨p, hp⟩ := hne
  have hle : rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB p.1 p.2 ≤
      rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn D' H p' hJ wJ xB := by
    exact Finset.le_sup' (s := Finset.univ)
      (f := fun p : ↥J × U => rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB p.1 p.2)
      (b := p) (by simp)
  exact le_trans (rt.newLocalAtomExpectation_nonneg B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB p.1 p.2) hle

lemma exists_argmax_newLocalCondAtom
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
      rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ wJ xB v a
        ≤ rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ wJ xB v a0 := by
  classical
  have hUpos : 0 < Fintype.card U := by
    simpa [BipartiteHost.n] using hn
  haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
  obtain ⟨a0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset U)
    (fun a : U => rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v a) Finset.univ_nonempty
  exact ⟨a0, fun a => hmax a (Finset.mem_univ a)⟩

noncomputable def newLocalArgmaxCond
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) (v : ↥J) : U :=
  (rt.exists_argmax_newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v).choose

noncomputable def localBValue
    (B : BipartiteHost U) (hn : 0 < B.n)
    (Uset : Finset V) (yI : ↥rt.I)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (W : ↥rt.R → U) :
    ↥(rt.Bset J) → U :=
  fun b =>
    if h : ∃ s : rt.ExtSample U Uset yI, s ∈ H ∧ s.1.2 = W then
      (Classical.choose h).1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩
    else defaultU B hn

lemma localBValue_eq_localB
    (B : BipartiteHost U) (hn : 0 < B.n)
    (Uset : Finset V) (yI : ↥rt.I)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (hDet : ∀ s ∈ H, ∀ t ∈ H, s.1.2 = t.1.2 → ∀ b : ↥(rt.Bset J),
      s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ = t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩)
    {s : rt.ExtSample U Uset yI} (hs : s ∈ H) :
    rt.localBValue B hn Uset yI D' H hJ s.1.2 = rt.localB J s.1 := by
  classical
  funext b
  unfold localBValue
  have h : ∃ s' : rt.ExtSample U Uset yI, s' ∈ H ∧ s'.1.2 = s.1.2 := ⟨s, hs, rfl⟩
  rw [dif_pos h]
  have hspec := Classical.choose_spec h
  have heq := hDet (Classical.choose h) hspec.1 s hs hspec.2 b
  exact heq

lemma newLocalArgmaxCond_representable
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
      q s.1.2 = rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ
        (rt.localW J s.1) (rt.localB J s.1) v := by
  refine ⟨fun W => rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H hJ (rt.restrictW W J)
    (rt.localBValue B hn Uset yI D' H hJ W) v, ?_⟩
  intro s hs
  dsimp only
  have hw : rt.restrictW s.1.2 J = rt.localW J s.1 := rfl
  have hb : rt.localBValue B hn Uset yI D' H hJ s.1.2 = rt.localB J s.1 :=
    rt.localBValue_eq_localB B hn Uset yI D' H hJ hDet hs
  rw [hw, hb]

noncomputable def newLocalCondAtomMaxSum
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
  ∑ v : ↥J,
    rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ wJ xB v
      (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v)

lemma newLocalT_le_condAtomMaxSum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
        D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J)) hJ wJ xB
      ≤ rt.newLocalCondAtomMaxSum B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ wJ xB := by
  classical
  unfold newLocalT
  apply Finset.sup'_le
  intro p hp
  have hAtom := rt.newLocalAtomExpectation_newPhase_eq_condAtom B hpos hE D hDI K
    h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2
    H hJ wJ xB p.1 p.2
  rw [hAtom]
  have hmax := (rt.exists_argmax_newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB p.1).choose_spec p.2
  refine le_trans hmax ?_
  have hnonneg : ∀ v : ↥J, 0 ≤ rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v
      (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v) := by
    intro v
    exact condProb_nonneg _ _ _
  refine Finset.single_le_sum (s := Finset.univ)
    (f := fun v : ↥J => rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v
      (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v)) ?_ (Finset.mem_univ p.1)
  intro v _
  exact hnonneg v

lemma sum_condAtom_eq_prob_general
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
        rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v
          (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ z.1 z.2 v))
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v =
            rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H hJ
              (rt.localW J s.1) (rt.localB J s.1) v)) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let W : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let Fz : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) →
      Finset (rt.ExtSample U Uset yI) :=
    fun z => Finset.univ.filter (fun s => W s = z)
  let qv : rt.ExtSample U Uset yI → U :=
    fun s => rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ (W s).1 (W s).2 v
  let E : Finset (rt.ExtSample U Uset yI) :=
    H ∩ Finset.univ.filter (fun s => rt.localX hJ s.1 v = qv s)
  change (∑ z,
      p.prob (Fz z) * rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v
        (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) = p.prob E
  have hfiber : ∀ z, Fz z = Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ z.1 z.2) := by
    intro z
    ext s
    unfold localEvent
    simp [Fz, W, Prod.ext_iff]
  have hterm : ∀ z, p.prob (Fz z) * rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v
        (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v) =
      p.prob (Fz z ∩ H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.localX hJ s.1 v =
          rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) := by
    intro z
    rw [show rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v
          (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ z.1 z.2 v) =
        condProb p (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ rt.localEvent hJ z.1 z.2))
          (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.localX hJ s.1 v =
              rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) from rfl]
    rw [← hfiber z]
    rw [← prob_inter_eq_prob_mul_condProb p (Fz z)
      (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.localX hJ s.1 v =
          rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ z.1 z.2 v))]
    congr 1
    ext s
    simp only [Finset.mem_inter]
    tauto
  have hset : ∀ z, Fz z ∩ H ∩ Finset.univ.filter
        (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v =
            rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H hJ z.1 z.2 v) = E ∩ Fz z := by
    intro z
    ext s
    constructor
    · intro hs
      have h1 := Finset.mem_inter.mp hs
      have h2 := Finset.mem_inter.mp h1.1
      have hWs : W s = z := (Finset.mem_filter.mp h2.1).2
      have hH : s ∈ H := h2.2
      have hX : rt.localX hJ s.1 v =
          rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ z.1 z.2 v :=
        (Finset.mem_filter.mp h1.2).2
      refine Finset.mem_inter.mpr ⟨?_, h2.1⟩
      refine Finset.mem_inter.mpr ⟨hH, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [qv]
      rw [hWs]
      exact hX
    · intro hs
      have h1 := Finset.mem_inter.mp hs
      have hE' : s ∈ E := h1.1
      have hF : s ∈ Fz z := h1.2
      have h2 := Finset.mem_inter.mp hE'
      have hH : s ∈ H := h2.1
      have hXq : rt.localX hJ s.1 v = qv s :=
        (Finset.mem_filter.mp h2.2).2
      have hWs : W s = z := (Finset.mem_filter.mp hF).2
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hF, hH⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [qv] at hXq
      rw [hWs] at hXq
      exact hXq
  calc
    (∑ z, p.prob (Fz z) * rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v
        (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) =
      ∑ z, p.prob (Fz z ∩ H ∩ Finset.univ.filter
        (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v =
            rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) := by
          apply Finset.sum_congr rfl
          intro z _
          exact hterm z
    _ = ∑ z, p.prob (E ∩ Fz z) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [hset z]
    _ = p.prob E := by
          have hpartition := prob_eq_sum_prob_fiber p E W
          exact hpartition.symm

lemma newLocalT_expect_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (η : ℝ)
    (hUnsel : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v = q s.1.2)) ≤ η)
    (hArg : ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
      q s.1.2 = rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ
        (rt.localW J s.1) (rt.localB J s.1) v) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).expect (fun ω =>
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
          D' H
          (rt.innerPhaseLaw B hpos hE D'
            (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn D' J)) hJ
          (rt.localW J ω) (rt.localB J ω))
      ≤ (Fintype.card ↥J : ℝ) * η := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let p' := rt.innerPhaseLaw B hpos hE D'
    (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let Wext : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let t : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun z => rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn D' H p' hJ z.1 z.2
  let F : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun z => rt.newLocalCondAtomMaxSum B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2
  change p'.expect (fun ω => t (W ω)) ≤ (Fintype.card ↥J : ℝ) * η
  have hcoord := rt.innerPhaseLaw_condCoord_eq_extendedLaw B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ
  have hmass : ∀ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
      p'.prob (Finset.univ.filter (fun ω : rt.Sample U => W ω = z))
        = p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            Wext s = z)) := by
    intro z
    have hm := congrArg (fun q => q.mass z) hcoord
    rw [FinProb.map_mass_eq_prob_fiber, FinProb.map_mass_eq_prob_fiber] at hm
    exact hm
  calc
    p'.expect (fun ω => t (W ω)) =
        ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          p'.prob (Finset.univ.filter (fun ω : rt.Sample U => W ω = z)) * t z := by
          exact FinProb.expect_eq_sum_fiber p' W t
    _ = ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            Wext s = z)) * t z := by
          apply Finset.sum_congr rfl
          intro z _
          rw [hmass z]
    _ ≤ ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            Wext s = z)) * F z := by
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left
            (rt.newLocalT_le_condAtomMaxSum B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H hJ
              z.1 z.2) (p.prob_nonneg _)
    _ = ∑ v : ↥J, ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            Wext s = z)) *
          rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ z.1 z.2 v
            (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H hJ z.1 z.2 v) := by
          dsimp only [F, newLocalCondAtomMaxSum]
          calc
            (∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
              p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
                Wext s = z)) *
                ∑ v : ↥J,
                  rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
                    hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v
                    (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
                      hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) =
              ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U), ∑ v : ↥J,
                p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
                  Wext s = z)) *
                  rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
                    hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v
                    (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
                      hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v) := by
              apply Finset.sum_congr rfl
              intro z _
              rw [Finset.mul_sum]
            _ = ∑ v : ↥J, ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
                p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
                  Wext s = z)) *
                  rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
                    hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v
                    (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
                      hU uI yI huU hyB r1 r2 hn D' H hJ z.1 z.2 v) := by
              rw [Finset.sum_comm]
    _ = ∑ v : ↥J,
          p.prob (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.localX hJ s.1 v =
              rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' H hJ
                (rt.localW J s.1) (rt.localB J s.1) v)) := by
          apply Finset.sum_congr rfl
          intro v _
          exact rt.sum_condAtom_eq_prob_general B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H hJ v
    _ = ∑ v : ↥J,
          p.prob (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.localX hJ s.1 v = (Classical.choose (hArg v)) s.1.2)) := by
          apply Finset.sum_congr rfl
          intro v _
          have hset : (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
              rt.localX hJ s.1 v =
                rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
                  hU uI yI huU hyB r1 r2 hn D' H hJ
                  (rt.localW J s.1) (rt.localB J s.1) v)) =
              (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
                rt.localX hJ s.1 v = (Classical.choose (hArg v)) s.1.2)) := by
            ext s
            constructor
            · intro hs
              have h1 := Finset.mem_inter.mp hs
              have hH : s ∈ H := h1.1
              have hX : rt.localX hJ s.1 v =
                  rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
                    hU uI yI huU hyB r1 r2 hn D' H hJ
                    (rt.localW J s.1) (rt.localB J s.1) v :=
                (Finset.mem_filter.mp h1.2).2
              refine Finset.mem_inter.mpr ⟨hH, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hX]
              exact (Classical.choose_spec (hArg v) s hH).symm
            · intro hs
              have h1 := Finset.mem_inter.mp hs
              have hH : s ∈ H := h1.1
              have hX : rt.localX hJ s.1 v =
                  (Classical.choose (hArg v)) s.1.2 :=
                (Finset.mem_filter.mp h1.2).2
              refine Finset.mem_inter.mpr ⟨hH, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hX]
              exact (Classical.choose_spec (hArg v) s hH)
          rw [hset]
    _ ≤ ∑ v : ↥J, η := by
          apply Finset.sum_le_sum
          intro v _
          exact hUnsel v (Classical.choose (hArg v))
    _ = (Fintype.card ↥J : ℝ) * η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma newLocalT_gt_prob_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (η δ' : ℝ)
    (hUnsel : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v = q s.1.2)) ≤ η)
    (hArg : ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
      q s.1.2 = rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ
        (rt.localW J s.1) (rt.localB J s.1) v)
    (hδ' : 0 < δ') :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
      (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' J)) hJ
            (rt.localW J s.1) (rt.localB J s.1) > δ'))
      ≤ (Fintype.card ↥J : ℝ) * η / δ' := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let p' := rt.innerPhaseLaw B hpos hE D'
    (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let Wext : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let f : rt.Sample U → ℝ := fun ω =>
    rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
      D' H p' hJ (rt.localW J ω) (rt.localB J ω)
  let Bf : Finset ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun z =>
      rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
        D' H p' hJ z.1 z.2 > δ')
  have hset_ext : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
          D' H p' hJ (rt.localW J s.1) (rt.localB J s.1) > δ')
      = Finset.univ.filter (fun s : rt.ExtSample U Uset yI => Wext s ∈ Bf) := by
    ext s
    simp [Bf, Wext]
  have hprob := rt.innerPhaseLaw_prob_condCoord_eq_extendedLaw B hpos hE D hDI K
    h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2
    J hJ Bf
  have hB : Finset.univ.filter (fun ω : rt.Sample U => W ω ∈ Bf) =
      Finset.univ.filter (fun ω : rt.Sample U => f ω > δ') := by
    ext ω
    simp [Bf, W, f]
  have hmarkov := FinProb.prob_gt_le_expect_div p' (f := f)
    (fun ω => rt.newLocalT_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H p' hJ (rt.localW J ω) (rt.localB J ω)) hδ'
  have hT := rt.newLocalT_expect_le B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H hJ η hUnsel hArg
  calc
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
      (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H p' hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
        = p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            Wext s ∈ Bf)) := by rw [hset_ext]
    _ = p'.prob (Finset.univ.filter (fun ω : rt.Sample U => W ω ∈ Bf)) := hprob.symm
    _ = p'.prob (Finset.univ.filter (fun ω : rt.Sample U => f ω > δ')) := by rw [hB]
    _ ≤ p'.prob (Finset.univ.filter (fun ω : rt.Sample U => δ' ≤ f ω)) := by
          apply FinProb.prob_mono p'
          intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          linarith
    _ ≤ p'.expect f / δ' := hmarkov
    _ ≤ ((Fintype.card ↥J : ℝ) * η) / δ' := by
          apply div_le_div_of_nonneg_right hT (le_of_lt hδ')

/-- The truncated new local weight `h'_J`. -/
noncomputable def newLocalWeightTrunc
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ) :
    rt.PhaseWeights U :=
  fun J xJ wJ xB =>
    if hJ : J ∈ rt.components D' then
      rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H J xJ wJ xB *
        (if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then 1 else 0)
    else 0

lemma newLocalWeightTrunc_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' δ' J xJ wJ xB := by
  classical
  by_cases hJ : J ∈ rt.components D'
  · simp only [newLocalWeightTrunc]
    rw [dif_pos hJ]
    refine mul_nonneg ?_ ?_
    · exact rt.newLocalWeight_nonneg B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H J xJ wJ xB
    · split_ifs <;> norm_num
  · simp only [newLocalWeightTrunc]
    rw [dif_neg hJ]

lemma newLocalWeightTrunc_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' δ' J xJ wJ xB ≤ 1 := by
  classical
  by_cases hJ : J ∈ rt.components D'
  · simp only [newLocalWeightTrunc]
    rw [dif_pos hJ]
    have ha0 : 0 ≤ rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H J xJ wJ xB :=
      rt.newLocalWeight_nonneg B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H J xJ wJ xB
    have ha1 : rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H J xJ wJ xB ≤ 1 :=
      rt.newLocalWeight_le_one B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H J xJ wJ xB
    have hb0 : 0 ≤ (if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hb1 : (if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    calc
      rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H J xJ wJ xB *
          (if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then 1 else 0)
          ≤ 1 * (if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then 1 else 0) :=
            mul_le_mul_of_nonneg_right ha1 hb0
      _ = (if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then 1 else 0) := by ring
      _ ≤ 1 := hb1
  · simp only [newLocalWeightTrunc]
    rw [dif_neg hJ]
    norm_num

lemma newLocalWeightTrunc_pos_support
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    (hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    {J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (hpos' : 0 < rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' δ' J xJ wJ xB) :
    rt.IsLocalEmbedding B xJ wJ xB := by
  classical
  have hnew : 0 < rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H J xJ wJ xB := by
    by_cases ht : rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ'
    · simp only [newLocalWeightTrunc] at hpos'
      rw [dif_pos hJ] at hpos'
      simpa [ht] using hpos'
    · have hzero : (0 : ℝ) < 0 := by
        simp only [newLocalWeightTrunc] at hpos'
        rw [dif_pos hJ] at hpos'
        simpa [ht] using hpos'
      exfalso
      exact (lt_irrefl (0 : ℝ)) hzero
  exact rt.newLocalWeight_pos_support B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H hH hJ xJ wJ xB hnew

lemma newLocalWeightTrunc_atomBound
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) (hδ' : 0 ≤ δ') :
    p'.condExpect (rt.localEvent hJ wJ xB)
      (fun ω => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
      ≤ δ' := by
  classical
  let s := rt.localEvent hJ wJ xB
  let c : ℝ := if rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ' then 1 else 0
  have hcongr : ∀ ω ∈ s,
      rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)
      = c * (rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) := by
    intro ω hω
    dsimp only [s] at hω
    unfold localEvent at hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hW : rt.localW J ω = wJ := hω.1
    have hB : rt.localB J ω = xB := hω.2
    simp only [newLocalWeightTrunc]
    rw [dif_pos hJ]
    rw [hW, hB]
    simp only [c]
    ring
  have hce : p'.condExpect s
      (fun ω => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
      = c * rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB v a := by
    calc
      p'.condExpect s (fun ω => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
          = p'.condExpect s (fun ω => c * (rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn D' H J
              (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
            (if rt.localX hJ ω v = a then 1 else 0))) :=
            FinProb.condExpect_congr_on p' s hcongr
      _ = c * p'.condExpect s (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn D' H J
              (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
            (if rt.localX hJ ω v = a then 1 else 0)) :=
            FinProb.condExpect_smul p' s c _
      _ = c * rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB v a := by rfl
  by_cases ht : rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB ≤ δ'
  · have hc : c = 1 := by simp [c, ht]
    rw [hce, hc, one_mul]
    have hle : rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB v a ≤
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB := by
      exact Finset.le_sup' (s := Finset.univ)
        (f := fun p : ↥J × U => rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H p' hJ wJ xB p.1 p.2)
        (b := (v, a)) (by simp)
    exact le_trans hle ht
  · have hc : c = 0 := by simp [c, ht]
    rw [hce, hc, zero_mul]
    exact hδ'

lemma newLocalWeightTrunc_condExpect_eq_newPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) (δ' : ℝ)
    (ht : rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
      D' H
      (rt.innerPhaseLaw B hpos hE D'
        (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' J)) hJ wJ xB ≤ δ') :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' J)) δ' J
            (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB)) H := by
  rw [← rt.newLocalWeight_condExpect_eq_newPhase B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H hJ wJ xB]
  apply FinProb.condExpect_congr_on
  intro ω hω
  simp only [newLocalWeightTrunc]
  rw [dif_pos hJ]
  have hω' := (Finset.mem_filter.mp hω).2
  have hw : rt.localW J ω = wJ := hω'.1
  have hb : rt.localB J ω = xB := hω'.2
  rw [hw, hb, if_pos ht]
  rw [mul_one]

lemma prob_H_inter_beta_lt_le_general
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D') (a : ℝ) (ha : 0 < a) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
      (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
            s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H < a))
    ≤ a := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let W : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let Fz : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) →
      Finset (rt.ExtSample U Uset yI) :=
    fun z => Finset.univ.filter (fun s => W s = z)
  let beta : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun z => condProb p (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ z.1 z.2)) H
  let C : Finset (rt.ExtSample U Uset yI) :=
    Finset.univ.filter (fun s => beta (W s) < a)
  change p.prob (H ∩ C) ≤ a
  have hfiber : ∀ z, Fz z = Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ z.1 z.2) := by
    intro z
    ext s
    unfold localEvent
    simp [Fz, W, Prod.ext_iff]
  have hpart := prob_eq_sum_prob_fiber p (H ∩ C) W
  have hle : ∀ z, p.prob ((H ∩ C) ∩ Fz z) ≤ a * p.prob (Fz z) := by
    intro z
    by_cases hb : beta z < a
    · have hsub : Fz z ⊆ C := by
        intro s hs
        have hWs : W s = z := (Finset.mem_filter.mp hs).2
        have hb' : beta (W s) < a := by
          rw [hWs]
          exact hb
        simpa [C] using hb'
      have hinter : C ∩ Fz z = Fz z := Finset.inter_eq_right.mpr hsub
      have hset : (H ∩ C) ∩ Fz z = H ∩ Fz z := by
        rw [Finset.inter_assoc, hinter]
      rw [hset, Finset.inter_comm, prob_inter_eq_prob_mul_condProb]
      have hcond : condProb p (Fz z) H = beta z := by
        rw [hfiber z]
      rw [hcond]
      rw [mul_comm a (p.prob (Fz z))]
      exact mul_le_mul_of_nonneg_left (le_of_lt hb) (p.prob_nonneg _)
    · have hdisj : (H ∩ C) ∩ Fz z = ∅ := by
        ext s
        constructor
        · intro hs
          have h1 := Finset.mem_inter.mp hs
          have hC : s ∈ C := (Finset.mem_inter.mp h1.1).2
          have hWs : W s = z := (Finset.mem_filter.mp h1.2).2
          have hbeta : beta (W s) < a := by
            simpa [C] using hC
          rw [hWs] at hbeta
          exact (hb hbeta).elim
        · intro hs
          exact (Finset.notMem_empty s hs).elim
      rw [hdisj]
      simp only [FinProb.prob_empty]
      exact mul_nonneg (le_of_lt ha) (p.prob_nonneg _)
  calc p.prob (H ∩ C) = ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
        p.prob ((H ∩ C) ∩ Fz z) := hpart
    _ ≤ ∑ z, a * p.prob (Fz z) := by
        apply Finset.sum_le_sum
        intro z _
        exact hle z
    _ = a * ∑ z, p.prob (Fz z) := by rw [Finset.mul_sum]
    _ = a := by
        have hsum : (∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
            p.prob (Fz z)) = 1 := by
          have h := prob_eq_sum_prob_fiber p
            (Finset.univ : Finset (rt.ExtSample U Uset yI)) W
          simpa [Fz] using h.symm
        rw [hsum, mul_one]

lemma IsGlobalEmbedding.phaseCoords_injective
    (B : BipartiteHost U) {ω : rt.Sample U} (h : rt.IsGlobalEmbedding B ω)
    {D : Finset V} (hDI : D ⊆ rt.I) :
    Function.Injective (rt.phaseCoords D hDI ω) := by
  classical
  let φ : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → V :=
    Sum.elim (fun d : ↥D => (d.1 : V)) (fun r => (r.1 : V))
  have hφ : Function.Injective φ := by
    intro x y hxy
    rcases x with d | rx <;> rcases y with d' | ry
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · exfalso
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at hxy
      have hdI : (d.1 : V) ∈ rt.I := hDI d.2
      have hrR : (ry.1 : V) ∈ rt.R := rt.Rset_subset_R (rt.I \ D) ry.2
      have hmem : (d.1 : V) ∈ rt.R := hxy ▸ hrR
      exact (Finset.disjoint_left.mp rt.R_disjoint_I hmem) hdI
    · exfalso
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at hxy
      have hdI : (d'.1 : V) ∈ rt.I := hDI d'.2
      have hrR : (rx.1 : V) ∈ rt.R := rt.Rset_subset_R (rt.I \ D) rx.2
      have hmem : (d'.1 : V) ∈ rt.R := hxy.symm ▸ hrR
      exact (Finset.disjoint_left.mp rt.R_disjoint_I hmem) hdI
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hcomp : rt.phaseCoords D hDI ω = (rt.fullMap ω) ∘ φ := by
    funext x
    rcases x with d | r
    · dsimp only [φ]
      change ω.1 ⟨d.1, hDI d.2⟩ = rt.fullMap ω d.1
      exact (rt.fullMap_inner (u := ⟨d.1, hDI d.2⟩) ω).symm
    · dsimp only [φ]
      change ω.2 ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩ = rt.fullMap ω r.1
      exact (rt.fullMap_root
        (r := ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩) ω).symm
  rw [hcomp]
  exact h.2.comp hφ

noncomputable def kernelUpdateEvent
    (B : BipartiteHost U) (Uset : Finset V) (yI : ↥rt.I)
    {D' : Finset V} (hDI' : D' ⊆ rt.I)
    (g : (↥rt.R → U) → (↥D' → U)) :
    Finset (rt.ExtSample U Uset yI) := by
  classical
  exact Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
    rt.IsGlobalEmbedding B s.1 ∧
      (fun d : ↥D' => s.1.1 ⟨d.1, hDI' d.2⟩) = g s.1.2)

lemma kernelUpdateEvent_support
    (B : BipartiteHost U) (Uset : Finset V) (yI : ↥rt.I)
    {D' : Finset V} (hDI' : D' ⊆ rt.I)
    (g : (↥rt.R → U) → (↥D' → U)) :
  ∀ s ∈ rt.kernelUpdateEvent B Uset yI hDI' g, rt.IsGlobalEmbedding B s.1 := by
  classical
  intro s hs
  unfold kernelUpdateEvent at hs
  rw [Finset.mem_filter] at hs
  exact hs.2.1

lemma kernelUpdateEvent_inj
    (B : BipartiteHost U) (Uset : Finset V) (yI : ↥rt.I)
    {D' : Finset V} (hDI' : D' ⊆ rt.I)
    (g : (↥rt.R → U) → (↥D' → U)) :
  ∀ s ∈ rt.kernelUpdateEvent B Uset yI hDI' g,
      Function.Injective (rt.phaseCoords D' hDI' s.1) := by
  classical
  intro s hs
  exact IsGlobalEmbedding.phaseCoords_injective rt B
    (rt.kernelUpdateEvent_support B Uset yI hDI' g s hs) hDI'

lemma kernelUpdateEvent_det
    (B : BipartiteHost U) (Uset : Finset V) (yI : ↥rt.I)
    {D' : Finset V} (hDI' : D' ⊆ rt.I)
    (g : (↥rt.R → U) → (↥D' → U))
    {J : Finset V} (hJ : J ∈ rt.components D') :
    ∀ s ∈ rt.kernelUpdateEvent B Uset yI hDI' g,
      ∀ t ∈ rt.kernelUpdateEvent B Uset yI hDI' g,
        s.1.2 = t.1.2 → ∀ b : ↥(rt.Bset J),
          s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ =
            t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ := by
  classical
  intro s hs t ht hW b
  unfold kernelUpdateEvent at hs ht
  rw [Finset.mem_filter] at hs ht
  have hs' := hs.2.2
  have ht' := ht.2.2
  let bD : ↥D' := ⟨b.1, rt.component_Bset_subset_D hJ b.2⟩
  have hsb := congrFun hs' bD
  have htb := congrFun ht' bD
  have hsame : s.1.1 ⟨b.1, hDI' (rt.component_Bset_subset_D hJ b.2)⟩ =
      t.1.1 ⟨b.1, hDI' (rt.component_Bset_subset_D hJ b.2)⟩ := by
    rw [hsb, htb, hW]
  have hI : (⟨b.1, rt.Bset_subset_I J b.2⟩ : ↥rt.I) =
      ⟨b.1, hDI' (rt.component_Bset_subset_D hJ b.2)⟩ := Subtype.ext rfl
  rw [hI]
  exact hsame

noncomputable def newPhaseGoodEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    Function.Injective (rt.phaseCoords D' (hD'.trans hDI) ω) ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' J)) hJ
            (rt.localW J ω) (rt.localB J ω) ≤ δ' ∧
        a ≤ condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
              s.1 ∈ rt.localEvent hJ (rt.localW J ω) (rt.localB J ω))) H)

noncomputable def newPhaseGoodEventExt
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
    Function.Injective (rt.phaseCoords D' (hD'.trans hDI) s.1) ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' J)) hJ
            (rt.localW J s.1) (rt.localB J s.1) ≤ δ' ∧
        a ≤ condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
              s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H)

lemma newPhaseGoodEvent_subset_phaseEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    rt.newPhaseGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a
      ⊆ rt.phaseEvent B hpos hE D' (hD'.trans hDI)
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J)
          (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' J)) δ')
          a := by
  classical
  intro ω hω
  unfold newPhaseGoodEvent at hω
  rw [Finset.mem_filter] at hω
  rcases hω with ⟨_, hinj, hgood⟩
  unfold phaseEvent
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hinj, ?_⟩
  intro J hJ
  have hgoodJ := hgood J hJ
  have ht := hgoodJ.1
  have hβ := hgoodJ.2
  have hmean := rt.newLocalWeightTrunc_condExpect_eq_newPhase B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2
    H hJ (rt.localW J ω) (rt.localB J ω) δ' ht
  change a ≤ (rt.innerPhaseLaw B hpos hE D'
    (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J)).condExpect
      (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω))
      (fun ω' => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J)) δ' J
        (rt.localX hJ ω') (rt.localW J ω') (rt.localB J ω'))
  rw [hmean]
  exact hβ

lemma newPhaseGoodEvent_prob_eq_ext
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).prob
        (rt.newPhaseGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a)
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (rt.newPhaseGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a) := by
  classical
  let Rtype := (↥D' ⊕ ↥(rt.Rset (rt.I \ D')) → U)
  let wFrom : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Rtype → (↥(rt.Rset J) → U) :=
    fun J hJ c => fun r : ↥(rt.Rset J) =>
      c (Sum.inr ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff hJ) r.2⟩)
  let xFrom : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Rtype → (↥(rt.Bset J) → U) :=
    fun J hJ c => fun b : ↥(rt.Bset J) =>
      c (Sum.inl ⟨b.1, rt.component_Bset_subset_D hJ b.2⟩)
  let P : Rtype → Prop := fun c =>
    Function.Injective c ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                hU uI yI huU hyB r1 r2 hn D' J)) hJ
            (wFrom J hJ c) (xFrom J hJ c) ≤ δ' ∧
        a ≤ condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
              s.1 ∈ rt.localEvent hJ (wFrom J hJ c) (xFrom J hJ c))) H
  let S : Finset Rtype := Finset.univ.filter P
  have hw : ∀ (ω : rt.Sample U) (J : Finset V) (hJ : J ∈ rt.components D'),
      wFrom J hJ (rt.phaseCoords D' (hD'.trans hDI) ω) = rt.localW J ω := by
    intro ω J hJ
    funext r
    change ω.2 ⟨r.1, _⟩ = ω.2 ⟨r.1, _⟩
    exact congrArg (fun x : ↥rt.R => ω.2 x) (Subtype.ext rfl)
  have hx : ∀ (ω : rt.Sample U) (J : Finset V) (hJ : J ∈ rt.components D'),
      xFrom J hJ (rt.phaseCoords D' (hD'.trans hDI) ω) = rt.localB J ω := by
    intro ω J hJ
    funext b
    change ω.1 ⟨b.1, _⟩ = ω.1 ⟨b.1, _⟩
    exact congrArg (fun x : ↥rt.I => ω.1 x) (Subtype.ext rfl)
  have hev : rt.newPhaseGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a =
      Finset.univ.filter (fun ω : rt.Sample U =>
        rt.phaseCoords D' (hD'.trans hDI) ω ∈ S) := by
    ext ω
    unfold newPhaseGoodEvent
    dsimp only [S, P]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨h.1, fun J hJ => ?_⟩
      have hJ' := h.2 J hJ
      simpa only [hw ω J hJ, hx ω J hJ] using hJ'
    · intro h
      refine ⟨h.1, fun J hJ => ?_⟩
      have hJ' := h.2 J hJ
      simpa only [hw ω J hJ, hx ω J hJ] using hJ'
  have hev_ext : rt.newPhaseGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a =
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.phaseCoords D' (hD'.trans hDI) s.1 ∈ S) := by
    ext s
    unfold newPhaseGoodEventExt
    dsimp only [S, P]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨h.1, fun J hJ => ?_⟩
      have hJ' := h.2 J hJ
      simpa only [hw s.1 J hJ, hx s.1 J hJ] using hJ'
    · intro h
      refine ⟨h.1, fun J hJ => ?_⟩
      have hJ' := h.2 J hJ
      simpa only [hw s.1 J hJ, hx s.1 J hJ] using hJ'
  rw [hev, hev_ext]
  rw [FinProb.prob_preimage_eq_map_prob
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J))
        (rt.phaseCoords D' (hD'.trans hDI)) S,
      FinProb.prob_preimage_eq_map_prob
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn)
        (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' (hD'.trans hDI) s.1) S]
  exact congrArg (fun q => q.prob S)
    (rt.innerPhaseLaw_map_phaseCoords_eq_extendedLaw B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2)

lemma newPhaseGoodEvent_prob_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a η c1 : ℝ)
    (hHge : c1 ≤ (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).prob H)
    (hHinj : ∀ s ∈ H, Function.Injective (rt.phaseCoords D' (hD'.trans hDI) s.1))
    (hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
              D' H
              (rt.innerPhaseLaw B hpos hE D'
                (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
                  hU uI yI huU hyB r1 r2 hn D' J)) hJ
              (rt.localW J s.1) (rt.localB J s.1) > δ'))
      ≤ (Fintype.card ↥J : ℝ) * η / δ')
    (hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
              s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H < a))
      ≤ a)
    (hSmall : (∑ J ∈ rt.components D',
      ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2) :
    c1 / 2 ≤ (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).prob
      (rt.phaseEvent B hpos hE D' (hD'.trans hDI)
        (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' J)
        (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H
          (rt.innerPhaseLaw B hpos hE D'
            (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn D' J)) δ')
        a) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let Ksel : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J
  let p' := rt.innerPhaseLaw B hpos hE D' Ksel
  let tBad : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.ExtSample U Uset yI) :=
    fun J hJ => Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
        D' H p' hJ (rt.localW J s.1) (rt.localB J s.1) > δ')
  let βBad : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.ExtSample U Uset yI) :=
    fun J hJ => Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      condProb p (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
        s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H < a)
  let badH : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.ExtSample U Uset yI) :=
    fun J hJ => tBad J hJ ∪ (H ∩ βBad J hJ)
  let bad : Finset V → Finset (rt.ExtSample U Uset yI) :=
    fun J => if hJ : J ∈ rt.components D' then badH J hJ else ∅
  let goodExt := rt.newPhaseGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a
  let good := rt.newPhaseGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a
  have hsub : H \ goodExt ⊆ (rt.components D').biUnion bad := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    obtain ⟨hsH, hsnotgood⟩ := hs
    by_contra hnotmem
    have hsgood : s ∈ goodExt := by
      unfold goodExt
      unfold newPhaseGoodEventExt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hHinj s hsH, ?_⟩
      intro J hJ
      have hnotmemJ : s ∉ bad J := by
        intro hmem
        apply hnotmem
        rw [Finset.mem_biUnion]
        exact ⟨J, hJ, hmem⟩
      have hbadH : s ∉ badH J hJ := by
        rw [show bad J = badH J hJ from dif_pos hJ] at hnotmemJ
        exact hnotmemJ
      have hnotT : s ∉ tBad J hJ := fun hm => hbadH (Finset.mem_union.mpr (Or.inl hm))
      have hnotB : s ∉ H ∩ βBad J hJ :=
        fun hm => hbadH (Finset.mem_union.mpr (Or.inr hm))
      refine ⟨?_, ?_⟩
      · by_contra hnot
        apply hnotT
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
      · by_contra hnot
        apply hnotB
        refine Finset.mem_inter.mpr ⟨hsH, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
    exact hsnotgood hsgood
  have hdiff_le : p.prob (H \ goodExt) ≤ c1 / 2 := by
    calc
      p.prob (H \ goodExt) ≤ p.prob ((rt.components D').biUnion bad) :=
        FinProb.prob_mono p hsub
      _ ≤ ∑ J ∈ rt.components D', p.prob (bad J) :=
        FinProb.prob_biUnion_le p (rt.components D') bad
      _ ≤ ∑ J ∈ rt.components D',
            ((Fintype.card ↥J : ℝ) * η / δ' + a) := by
            apply Finset.sum_le_sum
            intro J hJ
            have hbad : bad J = badH J hJ := dif_pos hJ
            rw [hbad]
            calc
              p.prob (badH J hJ) = p.prob (tBad J hJ ∪ (H ∩ βBad J hJ)) := rfl
              _ ≤ p.prob (tBad J hJ) + p.prob (H ∩ βBad J hJ) :=
                FinProb.prob_union_le_extra p (tBad J hJ) (H ∩ βBad J hJ)
              _ ≤ (Fintype.card ↥J : ℝ) * η / δ' + a :=
                add_le_add (hTbound J hJ) (hβbound J hJ)
      _ ≤ c1 / 2 := hSmall
  have hsplit := FinProb.prob_inter_add_prob_sdiff p H goodExt
  have hHgood : c1 / 2 ≤ p.prob (H ∩ goodExt) := by
    nlinarith
  have hgoodExt : c1 / 2 ≤ p.prob goodExt :=
    le_trans hHgood (FinProb.prob_mono p Finset.inter_subset_right)
  have hprob_eq : p.prob goodExt = p'.prob good :=
    (rt.newPhaseGoodEvent_prob_eq_ext B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a).symm
  have hphase_le : p'.prob good ≤ p'.prob (rt.phaseEvent B hpos hE D'
      (hD'.trans hDI) Ksel
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H p' δ') a) :=
    FinProb.prob_mono p'
      (rt.newPhaseGoodEvent_subset_phaseEvent B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a)
  calc
    c1 / 2 ≤ p.prob goodExt := hgoodExt
    _ = p'.prob good := hprob_eq
    _ ≤ p'.prob (rt.phaseEvent B hpos hE D' (hD'.trans hDI) Ksel
        (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H p' δ') a) := hphase_le

lemma newPhase_isPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a c0' : ℝ)
    (hδ' : 0 < δ') (ha : 0 < a) (hc0' : 0 < c0')
    (hSupportH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    (hprob : c0' ≤ (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)).prob
      (rt.phaseEvent B hpos hE D' (hD'.trans hDI)
        (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' J)
        (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H
          (rt.innerPhaseLaw B hpos hE D'
            (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
              hU uI yI huU hyB r1 r2 hn D' J)) δ')
        a)) :
    rt.IsPhase B hpos hE D' (hD'.trans hDI)
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J)) δ')
      δ' a c0' := by
  classical
  let Ksel : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J
  let p' := rt.innerPhaseLaw B hpos hE D' Ksel
  let h' := rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H p' δ'
  refine ⟨ha, hc0', le_of_lt hδ', ?_, ?_, ?_⟩
  · intro J hJ xJ wJ xB
    refine ⟨?_, ?_, ?_⟩
    · exact rt.newLocalWeightTrunc_nonneg B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' δ' J xJ wJ xB
    · exact rt.newLocalWeightTrunc_le_one B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' δ' J xJ wJ xB
    · intro hpos'
      exact rt.newLocalWeightTrunc_pos_support B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H p' δ' hSupportH hJ xJ wJ xB hpos'
  · intro J hJ wJ xB _ v a
    exact rt.newLocalWeightTrunc_atomBound B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H p' δ' hJ wJ xB v a (le_of_lt hδ')
  · exact hprob

lemma newPhase_isPhase_of_unselected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a η c1 : ℝ)
    (hδ' : 0 < δ') (ha : 0 < a) (hc1 : 0 < c1)
    (hSupportH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    (hHge : c1 ≤ (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).prob H)
    (hHinj : ∀ s ∈ H, Function.Injective (rt.phaseCoords D' (hD'.trans hDI) s.1))
    (hDet : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      ∀ s ∈ H, ∀ t ∈ H, s.1.2 = t.1.2 → ∀ b : ↥(rt.Bset J),
        s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ = t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩)
    (hUnsel : ∀ (J : Finset V) (hJ : J ∈ rt.components D')
        (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v = q s.1.2)) ≤ η)
    (hSmall : (∑ J ∈ rt.components D',
      ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2) :
    rt.IsPhase B hpos hE D' (hD'.trans hDI)
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J)) δ')
      δ' a (c1 / 2) := by
  classical
  let Ksel : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let p' := rt.innerPhaseLaw B hpos hE D' Ksel
  have hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H p' hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
        ≤ (Fintype.card ↥J : ℝ) * η / δ' := by
    intro J hJ
    have hArgJ : ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
        q s.1.2 = rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H hJ
          (rt.localW J s.1) (rt.localB J s.1) v := by
      intro v
      exact rt.newLocalArgmaxCond_representable B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ (hDet J hJ) v
    exact rt.newLocalT_gt_prob_le B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H hJ η δ'
      (hUnsel J hJ) hArgJ hδ'
  have hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      p.prob (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        condProb p (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
          s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H < a))
        ≤ a := by
    intro J hJ
    exact rt.prob_H_inter_beta_lt_le_general B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ a ha
  have hprob := rt.newPhaseGoodEvent_prob_ge B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 H δ' a η c1
    hHge hHinj hTbound hβbound hSmall
  exact rt.newPhase_isPhase B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn hD' H δ' a (c1 / 2) hδ' ha (by linarith) hSupportH hprob

lemma newPhase_isPhase_of_event
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (g : (↥rt.R → U) → (↥D' → U)) (δ' a η c1 : ℝ)
    (hδ' : 0 < δ') (ha : 0 < a) (hc1 : 0 < c1)
    (hHge : c1 ≤ (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).prob
        (rt.kernelUpdateEvent B Uset yI (hD'.trans hDI) g))
    (hUnsel : ∀ (J : Finset V) (hJ : J ∈ rt.components D')
        (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (rt.kernelUpdateEvent B Uset yI (hD'.trans hDI) g ∩
          Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.localX hJ s.1 v = q s.1.2)) ≤ η)
    (hSmall : (∑ J ∈ rt.components D',
      ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2) :
    rt.IsPhase B hpos hE D' (hD'.trans hDI)
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' (rt.kernelUpdateEvent B Uset yI (hD'.trans hDI) g)
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J)) δ')
      δ' a (c1 / 2) := by
  exact rt.newPhase_isPhase_of_unselected B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2
    (rt.kernelUpdateEvent B Uset yI (hD'.trans hDI) g) δ' a η c1 hδ' ha hc1
    (rt.kernelUpdateEvent_support B Uset yI (hD'.trans hDI) g)
    hHge
    (rt.kernelUpdateEvent_inj B Uset yI (hD'.trans hDI) g)
    (fun J hJ => rt.kernelUpdateEvent_det B Uset yI (hD'.trans hDI) g hJ)
    hUnsel hSmall

end LeafRootedTree

end LeafCondition
