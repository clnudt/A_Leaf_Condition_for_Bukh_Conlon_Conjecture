import LeafCondition.PhaseAcceptedLocalWeight

/-! # The accepted conditional mean and the beta bad-mass estimate

The paper's kernel update uses \(\beta_J=\PP(\mathcal H\mid W_J,X_{B_J})\)
(integrated over the acceptance coins) and the estimate
\(\PP(\mathcal H,\beta_J<a)\le a\).  This file defines `acceptedCondMean` and
proves that estimate.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def acceptedCondMean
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
  (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).condExpect
    (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      s.1 ∈ rt.localEvent hJ wJ xB))
    (rt.acceptedWeight B hpos D hDI K h yI H)

lemma acceptedCondMean_nonneg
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
    0 ≤ rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn D' H hJ wJ xB := by
  unfold acceptedCondMean
  exact condExpect_nonneg _ _ (fun s =>
    rt.acceptedWeight_nonneg B hpos D hDI K h hphase.2.2.2.1 yI H s)

lemma acceptedCondMean_le_one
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
    rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn D' H hJ wJ xB ≤ 1 := by
  unfold acceptedCondMean
  exact condExpect_le_one_of_le_one _ _
    (fun s => rt.acceptedWeight_le_one B hpos D hDI K h hphase.2.2.2.1 yI H s)

lemma acceptedLocalWeight_condExpect_eq_acceptedCondMean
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
      rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn D' H hJ wJ xB := by
  simpa [acceptedCondMean] using
    rt.acceptedLocalWeight_condExpect_eq B hpos hE D hDI K h δ τ c0 hphase hU uI
      yI huU hyB r1 r2 hn D' H p' hJ hC wJ xB

set_option maxHeartbeats 2000000 in
lemma acceptedCondMean_bad_mass_le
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
    (a : ℝ) (ha : 0 ≤ a) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
      (fun s : rt.ExtSample U Uset yI =>
        rt.acceptedWeight B hpos D hDI K h yI H s *
          (if rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) < a
           then 1 else 0))
      ≤ a := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let g : rt.ExtSample U Uset yI → ℝ :=
    rt.acceptedWeight B hpos D hDI K h yI H
  let W : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun s => (rt.localW J s.1, rt.localB J s.1)
  let β : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun z => rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H hJ z.1 z.2
  let Aβ : Finset ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun z => β z < a)
  have hβ : ∀ z, p.condExpect (coordFiber W z) g = β z := by
    intro z
    dsimp only [β]
    unfold acceptedCondMean
    congr 1
    ext s
    simp [coordFiber, W, localEvent, Prod.ext_iff]
  have hcond_univ : ∀ (q : FinProb ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)))
      (f : ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) → ℝ),
      q.condExpect Finset.univ f = q.expect f := by
    intro q f
    unfold FinProb.condExpect FinProb.expect
    rw [FinProb.prob_univ, div_one]
  have hmain := condExpect_map_fiber_identity_weight p W g Finset.univ Aβ
  have hL : (p.map W).condExpect Finset.univ
      (fun c => p.condExpect (coordFiber W c) g * (if c ∈ Aβ then 1 else 0))
      = p.expect (fun s => β (W s) * (if β (W s) < a then 1 else 0)) := by
    rw [hcond_univ]
    have hcont : (fun c : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) =>
        p.condExpect (coordFiber W c) g * (if c ∈ Aβ then 1 else 0))
        = fun c => β c * (if β c < a then 1 else 0) := by
      funext c
      rw [hβ c]
      have hAβ : c ∈ Aβ ↔ β c < a := by simp [Aβ]
      by_cases hc : β c < a
      · rw [if_pos (hAβ.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hAβ.mp h)), if_neg hc]
    rw [hcont, FinProb.expect_map]
  have hR : p.condExpect (coordPreimage W Finset.univ)
      (fun s => g s * (if W s ∈ Aβ then 1 else 0))
      = p.expect (fun s => g s * (if β (W s) < a then 1 else 0)) := by
    have hpre : coordPreimage W Finset.univ = Finset.univ := by
      ext s; simp [coordPreimage]
    rw [hpre]
    unfold FinProb.condExpect FinProb.expect
    rw [FinProb.prob_univ, div_one]
    apply Finset.sum_congr rfl
    intro s _
    have hA : W s ∈ Aβ ↔ β (W s) < a := by simp [Aβ]
    by_cases h : β (W s) < a <;> simp [h, hA]
  have hTower : p.expect (fun s => g s * (if β (W s) < a then 1 else 0))
      = p.expect (fun s => β (W s) * (if β (W s) < a then 1 else 0)) := by
    rw [← hL, hmain, hR]
  rw [show (fun s : rt.ExtSample U Uset yI =>
      rt.acceptedWeight B hpos D hDI K h yI H s *
        (if rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) < a
         then 1 else 0)) = fun s => g s * (if β (W s) < a then 1 else 0) from by
      funext s; simp [g, β, W] ]
  rw [hTower]
  calc
    p.expect (fun s => β (W s) * (if β (W s) < a then 1 else 0))
        ≤ p.expect (fun _ => a) := by
          apply FinProb.expect_mono
          intro s
          by_cases h : β (W s) < a
          · rw [if_pos h]
            simpa using le_of_lt h
          · rw [if_neg h]
            simpa using ha
    _ = a := by simp

noncomputable def acceptedGoodEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (hD'I : D' ⊆ rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    Function.Injective (rt.phaseCoords D' hD'I ω) ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ (rt.localW J ω) (rt.localB J ω) ≤ δ' ∧
          a ≤ rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ (rt.localW J ω) (rt.localB J ω))

noncomputable def acceptedGoodEventExt
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (hD'I : D' ⊆ rt.I)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a : ℝ) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
    s.1 ∈ rt.acceptedGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' hD'I H δ' a)

set_option maxHeartbeats 3000000 in
lemma acceptedGoodEvent_prob_eq_map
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
    (p' : FinProb (rt.Sample U))
    (hC : p'.map (rt.phaseCoords D' hD'I) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' hD'I s.1)) :
    p'.prob (rt.acceptedGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' hD'I H δ' a)
      =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (rt.acceptedGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' hD'I H δ' a) := by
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
        rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ (wFrom J hJ c) (xFrom J hJ c) ≤ δ' ∧
          a ≤ rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' H hJ (wFrom J hJ c) (xFrom J hJ c)
  let S : Finset Rtype := Finset.univ.filter P
  have hw : ∀ (ω : rt.Sample U) (J : Finset V) (hJ : J ∈ rt.components D'),
      wFrom J hJ (rt.phaseCoords D' hD'I ω) = rt.localW J ω := by
    intro ω J hJ
    funext r
    change ω.2 ⟨r.1, _⟩ = ω.2 ⟨r.1, _⟩
    exact congrArg (fun x : ↥rt.R => ω.2 x) (Subtype.ext rfl)
  have hx : ∀ (ω : rt.Sample U) (J : Finset V) (hJ : J ∈ rt.components D'),
      xFrom J hJ (rt.phaseCoords D' hD'I ω) = rt.localB J ω := by
    intro ω J hJ
    funext b
    change ω.1 ⟨b.1, _⟩ = ω.1 ⟨b.1, _⟩
    exact congrArg (fun x : ↥rt.I => ω.1 x) (Subtype.ext rfl)
  have hev : rt.acceptedGoodEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' hD'I H δ' a =
      Finset.univ.filter (fun ω : rt.Sample U =>
        rt.phaseCoords D' hD'I ω ∈ S) := by
    ext ω
    unfold acceptedGoodEvent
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
  have hev_ext : rt.acceptedGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' hD'I H δ' a =
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.phaseCoords D' hD'I s.1 ∈ S) := by
    ext s
    unfold acceptedGoodEventExt
    unfold acceptedGoodEvent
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
  rw [FinProb.prob_preimage_eq_map_prob p' (rt.phaseCoords D' hD'I) S,
    FinProb.prob_preimage_eq_map_prob
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn)
      (fun s : rt.ExtSample U Uset yI => rt.phaseCoords D' hD'I s.1) S]
  exact congrArg (fun q => q.prob S) hC

set_option maxHeartbeats 3000000 in
lemma acceptedGoodEvent_prob_ge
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
    (hSmall : (∑ J ∈ rt.components D', ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2) :
    c1 / 2 ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (rt.acceptedGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' hD'I H δ' a) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let g : rt.ExtSample U Uset yI → ℝ :=
    rt.acceptedWeight B hpos D hDI K h yI H
  let goodExt : Finset (rt.ExtSample U Uset yI) :=
    rt.acceptedGoodEventExt B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' hD'I H δ' a
  let tBad : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.ExtSample U Uset yI) :=
    fun J hJ => Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) > δ')
  let βBad : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.ExtSample U Uset yI) :=
    fun J hJ => Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) < a)
  let badH : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.ExtSample U Uset yI) :=
    fun J hJ => tBad J hJ ∪ βBad J hJ
  let bad : Finset V → Finset (rt.ExtSample U Uset yI) :=
    fun J => if hJ : J ∈ rt.components D' then badH J hJ else ∅
  have hg_nonneg : ∀ s : rt.ExtSample U Uset yI, 0 ≤ g s :=
    fun s => rt.acceptedWeight_nonneg B hpos D hDI K h hphase.2.2.2.1 yI H s
  have hg_le_one : ∀ s : rt.ExtSample U Uset yI, g s ≤ 1 :=
    fun s => rt.acceptedWeight_le_one B hpos D hDI K h hphase.2.2.2.1 yI H s
  have hsub : H \ goodExt ⊆ (rt.components D').biUnion bad := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    obtain ⟨hsH, hsnotgood⟩ := hs
    by_contra hnotmem
    have hsgood : s ∈ goodExt := by
      unfold goodExt acceptedGoodEventExt acceptedGoodEvent
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hHinj s hsH, fun J hJ => ?_⟩
      have hnotmemJ : s ∉ bad J := by
        intro hmem
        apply hnotmem
        rw [Finset.mem_biUnion]
        exact ⟨J, hJ, hmem⟩
      have hbadH : s ∉ badH J hJ := by
        rw [show bad J = badH J hJ from dif_pos hJ] at hnotmemJ
        exact hnotmemJ
      have hnotT : s ∉ tBad J hJ := fun hm =>
        hbadH (Finset.mem_union.mpr (Or.inl hm))
      have hnotB : s ∉ βBad J hJ := fun hm =>
        hbadH (Finset.mem_union.mpr (Or.inr hm))
      refine ⟨?_, ?_⟩
      · by_contra hnot
        apply hnotT
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
      · by_contra hnot
        apply hnotB
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
    exact hsnotgood hsgood
  have hHcomp : p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ H \ goodExt then 1 else 0))
      ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ (rt.components D').biUnion bad then 1 else 0)) := by
    apply FinProb.expect_mono
    intro s
    by_cases hs : s ∈ H \ goodExt
    · have hmem := hsub hs
      rw [if_pos hs, if_pos hmem]
    · rw [if_neg hs]
      simp only [mul_zero]
      exact mul_nonneg (hg_nonneg s) (by split_ifs <;> norm_num)
  have hunion : p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ (rt.components D').biUnion bad then 1 else 0))
      ≤ ∑ J ∈ rt.components D',
          p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if s ∈ bad J then 1 else 0)) := by
    calc
      p.expect (fun s : rt.ExtSample U Uset yI =>
          g s * (if s ∈ (rt.components D').biUnion bad then 1 else 0))
          ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
              ∑ J ∈ rt.components D', g s * (if s ∈ bad J then 1 else 0)) := by
            apply FinProb.expect_mono
            intro s
            by_cases hs : s ∈ (rt.components D').biUnion bad
            · obtain ⟨J, hJ, hsJ⟩ := Finset.mem_biUnion.mp hs
              rw [if_pos hs]
              simp only [mul_one]
              calc
                g s = g s * (if s ∈ bad J then 1 else 0) := by simp [hsJ]
                _ ≤ ∑ J' ∈ rt.components D',
                    g s * (if s ∈ bad J' then 1 else 0) :=
                    Finset.single_le_sum (s := rt.components D')
                      (f := fun J' : Finset V => g s * (if s ∈ bad J' then 1 else 0))
                      (fun J' _ => mul_nonneg (hg_nonneg s)
                        (by split_ifs <;> norm_num)) hJ
            · rw [if_neg hs]
              simp only [mul_zero]
              apply Finset.sum_nonneg
              intro J' _
              exact mul_nonneg (hg_nonneg s) (by split_ifs <;> norm_num)
      _ = ∑ J ∈ rt.components D',
          p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if s ∈ bad J then 1 else 0)) := by
            unfold FinProb.expect
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
  have hbadJ : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ bad J then 1 else 0))
      ≤ (Fintype.card ↥J : ℝ) * η / δ' + a := by
    intro J hJ
    rw [show bad J = badH J hJ from dif_pos hJ]
    calc
      p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if s ∈ badH J hJ then 1 else 0))
          ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
              g s * (if s ∈ tBad J hJ then 1 else 0) +
              g s * (if s ∈ βBad J hJ then 1 else 0)) := by
            apply FinProb.expect_mono
            intro s
            have hg := hg_nonneg s
            by_cases ht : s ∈ tBad J hJ
            · have hu : s ∈ badH J hJ := by simp [badH, ht]
              rw [if_pos hu, if_pos ht]
              have : g s ≤ g s + g s * (if s ∈ βBad J hJ then 1 else 0) := by
                have hnn : 0 ≤ g s * (if s ∈ βBad J hJ then 1 else 0) :=
                  mul_nonneg hg (by split_ifs <;> norm_num)
                linarith
              simpa using this
            · by_cases hb : s ∈ βBad J hJ
              · have hu : s ∈ badH J hJ := by simp [badH, hb]
                rw [if_pos hu, if_neg ht, if_pos hb]
                simp
              · have hu : s ∉ badH J hJ := by simp [badH, ht, hb]
                rw [if_neg hu, if_neg ht, if_neg hb]
                simp
      _ = p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if s ∈ tBad J hJ then 1 else 0)) +
          p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if s ∈ βBad J hJ then 1 else 0)) := by
            rw [FinProb.expect_add]
      _ ≤ (Fintype.card ↥J : ℝ) * η / δ' + a := by
            apply add_le_add
            · have hprob : p.prob (tBad J hJ) =
                  p.expect (fun s : rt.ExtSample U Uset yI =>
                    if s ∈ tBad J hJ then 1 else 0) := by
                rw [FinProb.expect_indicator p (tBad J hJ) (fun _ => 1)]
                simp [FinProb.prob]
              calc
                p.expect (fun s : rt.ExtSample U Uset yI =>
                    g s * (if s ∈ tBad J hJ then 1 else 0))
                    ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
                        if s ∈ tBad J hJ then 1 else 0) := by
                      apply FinProb.expect_mono
                      intro s
                      by_cases h : s ∈ tBad J hJ
                      · rw [if_pos h]
                        simpa using hg_le_one s
                      · simp [h]
                _ = p.prob (tBad J hJ) := by rw [hprob]
                _ ≤ (Fintype.card ↥J : ℝ) * η / δ' := hTbound J hJ
            · simpa [βBad] using hβbound J hJ
  have hcomp : p.expect (fun s : rt.ExtSample U Uset yI =>
      g s * (if s ∈ goodExt then 0 else 1)) ≤ c1 / 2 := by
    have hcomp_eq : p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ goodExt then 0 else 1)) =
        p.expect (fun s : rt.ExtSample U Uset yI =>
          g s * (if s ∈ H \ goodExt then 1 else 0)) := by
      unfold FinProb.expect
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ H
      · by_cases hF : s ∈ goodExt <;> simp [hs, hF]
      · have hg0 : g s = 0 := by
          unfold g acceptedWeight
          simp [hs]
        simp [hg0]
    rw [hcomp_eq]
    calc
      p.expect (fun s : rt.ExtSample U Uset yI =>
          g s * (if s ∈ H \ goodExt then 1 else 0))
          ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
              g s * (if s ∈ (rt.components D').biUnion bad then 1 else 0)) := hHcomp
      _ ≤ ∑ J ∈ rt.components D',
          p.expect (fun s : rt.ExtSample U Uset yI =>
            g s * (if s ∈ bad J then 1 else 0)) := hunion
      _ ≤ ∑ J ∈ rt.components D',
          ((Fintype.card ↥J : ℝ) * η / δ' + a) := by
            apply Finset.sum_le_sum
            intro J hJ
            exact hbadJ J hJ
      _ ≤ c1 / 2 := hSmall
  have hsplit : p.expect g =
      p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ goodExt then 1 else 0)) +
      p.expect (fun s : rt.ExtSample U Uset yI =>
        g s * (if s ∈ goodExt then 0 else 1)) := by
    unfold FinProb.expect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s ∈ goodExt <;> simp [h]
  have hA : c1 / 2 ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
      g s * (if s ∈ goodExt then 1 else 0)) := by
    have hge : c1 ≤ p.expect g := by simpa [g] using hHge
    rw [hsplit] at hge
    linarith
  have hA_le : p.expect (fun s : rt.ExtSample U Uset yI =>
      g s * (if s ∈ goodExt then 1 else 0)) ≤ p.prob goodExt := by
    calc
      p.expect (fun s : rt.ExtSample U Uset yI =>
          g s * (if s ∈ goodExt then 1 else 0))
          ≤ p.expect (fun s : rt.ExtSample U Uset yI =>
              if s ∈ goodExt then 1 else 0) := by
            apply FinProb.expect_mono
            intro s
            by_cases h : s ∈ goodExt
            · rw [if_pos h]
              simpa using hg_le_one s
            · simp [h]
      _ = p.prob goodExt := by
            rw [FinProb.expect_indicator p goodExt (fun _ => 1)]
            simp [FinProb.prob]
  exact le_trans hA hA_le

end LeafRootedTree

end LeafCondition
