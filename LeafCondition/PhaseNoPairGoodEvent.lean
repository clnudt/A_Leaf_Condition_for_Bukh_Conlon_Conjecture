import LeafCondition.PhaseNoPairWeights
import LeafCondition.PhaseNewWeights

/-! # No-selected-pair good-event and phase construction

The `newRootKernelMarginal` analogues of the good-event definition and the
`newPhaseGoodEvent` estimates.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma newLocalWeightTrunc_condExpect_eq_newPhase_newRootKernelMarginal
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
    (H : Finset (rt.ExtSample U Uset yI))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) (δ' : ℝ)
    (ht : rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
      D' H
      (rt.innerPhaseLaw B hpos hE D'
        (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ wJ xB ≤ δ') :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).condExpect
        (rt.localEvent hJ wJ xB)
        (fun ω => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ' J
            (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB)) H := by
  rw [← rt.newLocalWeight_condExpect_eq_newRootKernelMarginal B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H hJ wJ xB]
  apply FinProb.condExpect_congr_on
  intro ω hω
  simp only [newLocalWeightTrunc]
  rw [dif_pos hJ]
  have hω' := (Finset.mem_filter.mp hω).2
  have hw : rt.localW J ω = wJ := hω'.1
  have hb : rt.localB J ω = xB := hω'.2
  rw [hw, hb, if_pos ht]
  rw [mul_one]

noncomputable def newPhaseGoodEventNewRootKernelMarginal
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
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    Function.Injective (rt.phaseCoords D' (hD'.trans hDI) ω) ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
            (rt.localW J ω) (rt.localB J ω) ≤ δ' ∧
        a ≤ condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
              s'.1 ∈ rt.localEvent hJ (rt.localW J ω) (rt.localB J ω))) H)

noncomputable def newPhaseGoodEventExtNewRootKernelMarginal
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
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
    Function.Injective (rt.phaseCoords D' (hD'.trans hDI) s.1) ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
            D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
            (rt.localW J s.1) (rt.localB J s.1) ≤ δ' ∧
        a ≤ condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
              s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H)

lemma newPhaseGoodEvent_subset_phaseEvent_newRootKernelMarginal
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
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    rt.newPhaseGoodEventNewRootKernelMarginal B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a
      ⊆ rt.phaseEvent B hpos hE D' (hD'.trans hDI)
          (fun J => rt.newRootKernelMarginal B hpos hn D J K)
          (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H
            (rt.innerPhaseLaw B hpos hE D'
              (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ') a := by
  classical
  intro ω hω
  unfold newPhaseGoodEventNewRootKernelMarginal at hω
  rw [Finset.mem_filter] at hω
  rcases hω with ⟨_, hinj, hgood⟩
  unfold phaseEvent
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hinj, ?_⟩
  intro J hJ
  have hgoodJ := hgood J hJ
  have ht := hgoodJ.1
  have hβ := hgoodJ.2
  have hmean := rt.newLocalWeightTrunc_condExpect_eq_newPhase_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 H hJ (rt.localW J ω) (rt.localB J ω) δ' ht
  change a ≤ (rt.innerPhaseLaw B hpos hE D'
    (fun J => rt.newRootKernelMarginal B hpos hn D J K)).condExpect
      (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω))
      (fun ω' => rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ' J
        (rt.localX hJ ω') (rt.localW J ω') (rt.localB J ω'))
  rw [hmean]
  exact hβ

set_option maxHeartbeats 2000000 in
lemma newPhaseGoodEvent_prob_eq_ext_newRootKernelMarginal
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
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).prob
        (rt.newPhaseGoodEventNewRootKernelMarginal B hpos hE D hDI K h δ τ c0
          hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a)
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (rt.newPhaseGoodEventExtNewRootKernelMarginal B hpos hE D hDI K h δ τ c0
          hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a) := by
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
              (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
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
  have hev : rt.newPhaseGoodEventNewRootKernelMarginal B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a =
      Finset.univ.filter (fun ω : rt.Sample U =>
        rt.phaseCoords D' (hD'.trans hDI) ω ∈ S) := by
    ext ω
    unfold newPhaseGoodEventNewRootKernelMarginal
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
  have hev_ext : rt.newPhaseGoodEventExtNewRootKernelMarginal B hpos hE D hDI K h
        δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a =
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.phaseCoords D' (hD'.trans hDI) s.1 ∈ S) := by
    ext s
    unfold newPhaseGoodEventExtNewRootKernelMarginal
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
          (fun J => rt.newRootKernelMarginal B hpos hn D J K))
        (rt.phaseCoords D' (hD'.trans hDI)) S,
      FinProb.prob_preimage_eq_map_prob
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn)
        (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' (hD'.trans hDI) s.1) S]
  exact congrArg (fun q => q.prob S)
    (rt.innerPhaseLaw_map_phaseCoords_eq_extendedLaw_newRootKernelMarginal
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
      hyD' hr1 hr2)

set_option maxHeartbeats 2000000 in
lemma newPhaseGoodEvent_prob_ge_newRootKernelMarginal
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
                (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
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
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).prob
      (rt.phaseEvent B hpos hE D' (hD'.trans hDI)
        (fun J => rt.newRootKernelMarginal B hpos hn D J K)
        (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H
          (rt.innerPhaseLaw B hpos hE D'
            (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ')
        a) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let Kno : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelMarginal B hpos hn D J K
  let p' := rt.innerPhaseLaw B hpos hE D' Kno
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
  let goodExt := rt.newPhaseGoodEventExtNewRootKernelMarginal B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a
  let good := rt.newPhaseGoodEventNewRootKernelMarginal B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a
  have hsub : H \ goodExt ⊆ (rt.components D').biUnion bad := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    obtain ⟨hsH, hsnotgood⟩ := hs
    by_contra hnotmem
    have hsgood : s ∈ goodExt := by
      unfold goodExt
      unfold newPhaseGoodEventExtNewRootKernelMarginal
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
    (rt.newPhaseGoodEvent_prob_eq_ext_newRootKernelMarginal B hpos hE D hDI K h
      δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a).symm
  have hphase_le : p'.prob good ≤ p'.prob (rt.phaseEvent B hpos hE D'
      (hD'.trans hDI) Kno
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H p' δ') a) :=
    FinProb.prob_mono p'
      (rt.newPhaseGoodEvent_subset_phaseEvent_newRootKernelMarginal B hpos hE D hDI
        K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a)
  calc
    c1 / 2 ≤ p.prob goodExt := hgoodExt
    _ = p'.prob good := hprob_eq
    _ ≤ p'.prob (rt.phaseEvent B hpos hE D' (hD'.trans hDI) Kno
        (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H p' δ') a) := hphase_le

lemma newPhase_isPhase_newRootKernelMarginal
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
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).prob
      (rt.phaseEvent B hpos hE D' (hD'.trans hDI)
        (fun J => rt.newRootKernelMarginal B hpos hn D J K)
        (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H
          (rt.innerPhaseLaw B hpos hE D'
            (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ')
        a)) :
    rt.IsPhase B hpos hE D' (hD'.trans hDI)
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ')
      δ' a c0' := by
  classical
  let Kno : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelMarginal B hpos hn D J K
  let p' := rt.innerPhaseLaw B hpos hE D' Kno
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

set_option maxHeartbeats 2000000 in
lemma newPhase_isPhase_of_unselected_newRootKernelMarginal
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
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ')
      δ' a (c1 / 2) := by
  classical
  let Kno : (J : Finset V) → RootKernel (U := U) rt J :=
    fun J => rt.newRootKernelMarginal B hpos hn D J K
  let p' := rt.innerPhaseLaw B hpos hE D' Kno
  have hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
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
    exact rt.newLocalT_gt_prob_le_newRootKernelMarginal B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H hJ η δ'
      (hUnsel J hJ) hArgJ hδ'
  have hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (Finset.univ.filter (fun s' : rt.ExtSample U Uset yI =>
              s'.1 ∈ rt.localEvent hJ (rt.localW J s.1) (rt.localB J s.1))) H < a))
      ≤ a := by
    intro J hJ
    exact rt.prob_H_inter_beta_lt_le_general B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hJ a ha
  have hprob := rt.newPhaseGoodEvent_prob_ge_newRootKernelMarginal B hpos hE D hDI
    K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H δ' a η c1
    hHge hHinj hTbound hβbound hSmall
  exact rt.newPhase_isPhase_newRootKernelMarginal B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn hD' H δ' a (c1 / 2) hδ' ha (by linarith) hSupportH hprob

end LeafRootedTree

end LeafCondition
