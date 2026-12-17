import LeafCondition.PhaseAcceptedGoodEvent

/-! # Accepted phase-step weights and atom bounds

This file defines the truncated accepted local weights
\(h'_J=\tilde h_J\mathbf 1_{\{\tilde t_J\le\delta'\}}\) and proves the support
and atom-bound conditions of Definition 3.1 for the new phase.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def acceptedLocalWeightTrunc
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI)) (δ' : ℝ) :
    rt.PhaseWeights U :=
  fun J xJ wJ xB => if hJ : J ∈ rt.components D' then
    rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H J xJ wJ xB *
      (if rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ wJ xB ≤ δ' then 1 else 0)
  else 0

lemma acceptedLocalCondAtom_le_acceptedLocalT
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
    rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v a
      ≤ rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn D' H hJ wJ xB := by
  classical
  unfold acceptedLocalT
  exact Finset.le_sup' (s := Finset.univ)
    (f := fun p : ↥J × U =>
      rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB p.1 p.2)
    (b := (v, a)) (by simp)

lemma acceptedLocalWeightTrunc_phaseSupport
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI)) (δ' : ℝ)
    (hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1) :
    rt.phaseSupport B D'
      (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H δ') := by
  classical
  intro J hJ xJ wJ xB
  unfold acceptedLocalWeightTrunc
  rw [dif_pos hJ]
  let h0 := rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn D' H J xJ wJ xB
  let c : ℝ := if rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ wJ xB ≤ δ' then 1 else 0
  have h0_nonneg : 0 ≤ h0 :=
    rt.acceptedLocalWeight_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB
  have h0_le : h0 ≤ 1 :=
    rt.acceptedLocalWeight_le_one B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J xJ wJ xB
  have hc_nonneg : 0 ≤ c := by
    unfold c
    split_ifs <;> norm_num
  have hc_le : c ≤ 1 := by
    unfold c
    split_ifs <;> norm_num
  refine ⟨mul_nonneg h0_nonneg hc_nonneg, ?_, ?_⟩
  · calc
      h0 * c ≤ 1 * 1 :=
        mul_le_mul h0_le hc_le hc_nonneg (by norm_num)
      _ = 1 := by norm_num
  · intro hpos'
    have h0_pos : 0 < h0 := by
      by_contra h
      push_neg at h
      have := mul_nonpos_of_nonpos_of_nonneg h hc_nonneg
      linarith
    exact rt.acceptedLocalWeight_pos_support B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H hH hJ xJ wJ xB h0_pos

set_option maxHeartbeats 3000000 in
lemma acceptedLocalWeightTrunc_phaseAtomBound
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.ExtSample U Uset yI)) (δ' : ℝ)
    (K' : (J : Finset V) → RootKernel (U := U) rt J)
    (hC : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.innerPhaseLaw B hpos hE D' K').map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (rt.localCoordExt Uset yI hJ))
    (hδ' : 0 ≤ δ') :
    rt.phaseAtomBound B hpos hE D' K'
      (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H δ') δ' := by
  classical
  intro J hJ wJ xB hprob v a
  let p' := rt.innerPhaseLaw B hpos hE D' K'
  let S := rt.localEvent hJ wJ xB
  let h0 : rt.Sample U → ℝ := fun ω =>
    rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)
  let g : rt.Sample U → ℝ := fun ω =>
    h0 ω * (if rt.localX hJ ω v = a then 1 else 0)
  let c : ℝ := if rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ wJ xB ≤ δ' then 1 else 0
  have hcongr : p'.condExpect S
      (fun ω => rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H δ' J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
      = p'.condExpect S (fun ω => c * g ω) := by
    apply FinProb.condExpect_congr_on p' S
    intro ω hω
    have hW : rt.localW J ω = wJ := (Finset.mem_filter.mp hω).2.1
    have hB : rt.localB J ω = xB := (Finset.mem_filter.mp hω).2.2
    unfold acceptedLocalWeightTrunc
    rw [dif_pos hJ]
    dsimp only [h0, g, c]
    rw [hW, hB]
    ring
  have hpull : p'.condExpect S (fun ω => c * g ω) = c * p'.condExpect S g := by
    unfold FinProb.condExpect
    change (∑ a ∈ S, p'.mass a * (c * g a)) / p'.prob S =
      c * ((∑ a ∈ S, p'.mass a * g a) / p'.prob S)
    have hnum : (∑ a ∈ S, p'.mass a * (c * g a)) =
        c * ∑ a ∈ S, p'.mass a * g a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hnum]
    ring
  have hsub := rt.acceptedLocalWeight_subatom_projection B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn D' H p' hJ (by simpa [p'] using hC J hJ) wJ xB v a
  have hsub' : p'.condExpect S g =
      rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v a := by
    calc
      p'.condExpect S g =
          (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn).condExpect
            (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
              s.1 ∈ rt.localEvent hJ wJ xB))
            (fun s => if rt.localX hJ s.1 v = a then
              rt.acceptedWeight B hpos D hDI K h yI H s else 0) := by
            simpa [S, g, h0] using hsub
      _ = rt.acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ wJ xB v a := by
            unfold acceptedLocalCondAtom
            congr 1
            funext s
            by_cases h : rt.localX hJ s.1 v = a <;> simp [h, mul_comm]
  rw [hcongr, hpull, hsub']
  unfold c
  by_cases ht : rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ wJ xB ≤ δ'
  · rw [if_pos ht, one_mul]
    exact le_trans
      (rt.acceptedLocalCondAtom_le_acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' H hJ wJ xB v a) ht
  · rw [if_neg ht, zero_mul]
    exact hδ'

set_option maxHeartbeats 3000000 in
lemma acceptedGoodEvent_subset_phaseEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (hD'I : D' ⊆ rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ)
    (K' : (J : Finset V) → RootKernel (U := U) rt J)
    (hC : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.innerPhaseLaw B hpos hE D' K').map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (rt.localCoordExt Uset yI hJ)) :
    rt.acceptedGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn D' hD'I H δ' a ⊆
      rt.phaseEvent B hpos hE D' hD'I K'
        (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H δ') a := by
  classical
  intro ω hω
  rw [acceptedGoodEvent, Finset.mem_filter] at hω
  obtain ⟨_, hω'⟩ := hω
  unfold phaseEvent phaseEventPred
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hω'.1, fun J hJ => ?_⟩
  let p' := rt.innerPhaseLaw B hpos hE D' K'
  let S := rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)
  have hmean := rt.acceptedLocalWeight_condExpect_eq_acceptedCondMean B hpos hE D hDI
    K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn D' H p' hJ
    (by simpa [p'] using hC J hJ) (rt.localW J ω) (rt.localB J ω)
  have hcongr : p'.condExpect S
      (fun ω' => rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' H δ' J
          (rt.localX hJ ω') (rt.localW J ω') (rt.localB J ω'))
      = p'.condExpect S
          (fun ω' => rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H J
            (rt.localX hJ ω') (rt.localW J ω') (rt.localB J ω')) := by
    apply FinProb.condExpect_congr_on p' S
    intro ω' hωmem
    have hω'' : ω' ∈ rt.localEvent hJ (rt.localW J ω) (rt.localB J ω) := by
      simpa [S] using hωmem
    simp only [localEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω''
    have hW : rt.localW J ω' = rt.localW J ω := hω''.1
    have hB : rt.localB J ω' = rt.localB J ω := hω''.2
    have ht : rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ (rt.localW J ω) (rt.localB J ω) ≤ δ' :=
      (hω'.2 J hJ).1
    unfold acceptedLocalWeightTrunc
    rw [dif_pos hJ, hW, hB]
    simp [ht]
  calc
    a ≤ rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ (rt.localW J ω) (rt.localB J ω) :=
        (hω'.2 J hJ).2
    _ = p'.condExpect S
          (fun ω' => rt.acceptedLocalWeight B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H J
            (rt.localX hJ ω') (rt.localW J ω') (rt.localB J ω')) := hmean.symm
    _ = p'.condExpect S
          (fun ω' => rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' H δ' J
            (rt.localX hJ ω') (rt.localW J ω') (rt.localB J ω')) := hcongr.symm

set_option maxHeartbeats 3000000 in
lemma acceptedNewPhase_isPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (hD'I : D' ⊆ rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a η c1 : ℝ)
    (K' : (J : Finset V) → RootKernel (U := U) rt J)
    (hC : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.innerPhaseLaw B hpos hE D' K').map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (rt.localCoordExt Uset yI hJ))
    (hDphase : (rt.innerPhaseLaw B hpos hE D' K').map (rt.phaseCoords D' hD'I) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' hD'I s.1))
    (hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    (hHge : c1 ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H))
    (hHinj : ∀ s ∈ H, Function.Injective (rt.phaseCoords D' hD'I s.1))
    (hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
        ≤ (Fintype.card ↥J : ℝ) * η / δ')
    (hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) < a
             then 1 else 0))
        ≤ a)
    (hSmall : (∑ J ∈ rt.components D', ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2)
    (hδ' : 0 ≤ δ') (ha : 0 < a) (hc1 : 0 < c1) :
    rt.IsPhase B hpos hE D' hD'I K'
      (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H δ') δ' a (c1 / 2) := by
  refine ⟨ha, by linarith, hδ', ?_, ?_, ?_⟩
  · exact rt.acceptedLocalWeightTrunc_phaseSupport B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H δ' hH
  · exact rt.acceptedLocalWeightTrunc_phaseAtomBound B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' H δ' K' hC hδ'
  · have hge := rt.acceptedGoodEvent_prob_ge B hpos hE D hDI K h δ τ c0 hphase hU uI
      yI huU hyB r1 r2 hn D' hD'I H δ' a η c1 hHge hHinj hTbound hβbound hSmall
    have hEq := rt.acceptedGoodEvent_prob_eq_map B hpos hE D hDI K h δ τ c0 hphase hU uI
      yI huU hyB r1 r2 hn D' hD'I H δ' a
      (rt.innerPhaseLaw B hpos hE D' K') hDphase
    have hsub := rt.acceptedGoodEvent_subset_phaseEvent B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' hD'I H δ' a K' hC
    calc
      c1 / 2 ≤
          (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
            (rt.acceptedGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' hD'I H δ' a) := hge
      _ = (rt.innerPhaseLaw B hpos hE D' K').prob
            (rt.acceptedGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' hD'I H δ' a) := hEq.symm
      _ ≤ (rt.innerPhaseLaw B hpos hE D' K').prob
            (rt.phaseEvent B hpos hE D' hD'I K'
              (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                huU hyB r1 r2 hn D' H δ') a) :=
          FinProb.prob_mono _ hsub

end LeafRootedTree

end LeafCondition
