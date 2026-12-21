import LeafCondition.PhaseAcceptedOldBound
import LeafCondition.ForestCount

/-! # Strictness of the accepted maximal set

The accepted maximal set `Dstar` produced by the phase step is contained in
`D`.  The paper's component recovery bound shows that `Dstar` cannot equal
`D`: if `Dstar = D`, then predicting `X_D` from the root record would predict
the whole pending component `C ⊆ D` from the root record, contradicting the
joint prediction bound for `C`.

This file isolates that step.  The joint prediction bound itself is a
hypothesis `hJoint`; the remaining analytic work is to prove it for the
pending component `C` (the pending-component joint prediction bound).
-/

namespace LeafCondition

namespace LeafRootedTree

open Filter
open scoped Topology

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (rt : LeafRootedTree V)

/-- Restricting a coordinate assignment predictor along `C ⊆ D`. -/
lemma xAssignEvent_subset_of_subset
    {C D : Finset V} (hCD : C ⊆ D) (hCI : C ⊆ rt.I) (hDI : D ⊆ rt.I)
    (g : (↥rt.R → U) → (↥D → U)) :
    LeafCondition.xAssignEvent rt D hDI g ⊆
      LeafCondition.xAssignEvent rt C hCI (fun w c => g w ⟨c.1, hCD c.2⟩) := by
  intro ω hω
  simp only [LeafCondition.xAssignEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  funext c
  have h := congrFun hω ⟨c.1, hCD c.2⟩
  simpa using h

/-- The accepted mass of the acceptance event intersected with an event on the
inner assignment. -/
noncomputable def acceptedMassWithEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (ε : ℝ) (S : Finset (rt.Sample U)) : ℝ :=
  (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
    (fun s : rt.ExtSample U Uset yI =>
      rt.acceptedWeight B hpos D hDI K h yI
        (rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB) s *
        (if s.1 ∈ S then 1 else 0))

/-- The accepted joint prediction mass for the pending component `C`. -/
noncomputable def jointPredictionMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (ε : ℝ) (C : Finset V) (hCI : C ⊆ rt.I)
    (g : (↥rt.R → U) → (↥C → U)) : ℝ :=
  rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn ε
    (LeafCondition.xAssignEvent rt C hCI g)

lemma acceptedMassWithEvent_mono
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (ε : ℝ)
    {S1 S2 : Finset (rt.Sample U)} (hsub : S1 ⊆ S2) :
    rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn ε S1 ≤
      rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn ε S2 := by
  apply FinProb.expect_mono
  intro s
  have hw : 0 ≤ rt.acceptedWeight B hpos D hDI K h yI
      (rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB) s :=
    rt.acceptedWeight_nonneg B hpos D hDI K h hphase.2.2.2.1 yI _ s
  have hind : (if s.1 ∈ S1 then (1 : ℝ) else 0) ≤
      (if s.1 ∈ S2 then (1 : ℝ) else 0) := by
    by_cases h1 : s.1 ∈ S1
    · have h2 : s.1 ∈ S2 := hsub h1
      simp [h1, h2]
    · by_cases h2 : s.1 ∈ S2 <;> simp [h1, h2]
  exact mul_le_mul_of_nonneg_left hind hw

lemma extendedLaw_expect_acceptedWeight_supportEvent_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (ε : ℝ)
    (C : Finset V) (hCI : C ⊆ rt.I) (g : (↥rt.R → U) → (↥C → U)) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI
          (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
            (Dstar := C) hCI g)) =
      rt.jointPredictionMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn ε C hCI g := by
  rw [jointPredictionMass, acceptedMassWithEvent]
  congr 1
  funext s
  unfold acceptedWeight supportEvent
  by_cases hacc : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
  · by_cases hx : s.1 ∈ LeafCondition.xAssignEvent rt C hCI g
    · simp [hacc, hx]
    · simp [hacc, hx]
  · simp [hacc]

set_option maxHeartbeats 4000000 in
theorem Dstar_ne_of_jointPrediction
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (ε : ℝ)
    (f : ℕ → ℕ) (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).expect
        (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j))
          (h (f j)) yI
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j))))
    (C : Finset V) (hC : C ∈ rt.components (rt.I \ D))
    (hJointC : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ j in Filter.atTop,
      ∀ g : (↥rt.R → S.W (f j)) → (↥C → S.W (f j)),
        rt.jointPredictionMass (B := S.B (f j)) (hpos := S.hposAt (f j))
          (hE := S.hEAt (f j)) (D := D) (hDI := hDI) (K := Kfun (f j))
          (h := h (f j)) (δ := δ (f j)) (τ := τ) (c0 := c0)
          (hphase := hphase (f j)) (hU := hU) (uI := uI) (yI := yI)
          (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
          (hn := S.hnAt (f j)) (ε := ε) (C := C)
          (hCI := (rt.component_subset_I_sdiff hC).trans Finset.sdiff_subset) g ≤ ε') :
    Dstar ≠ D := by
  intro hEq
  have hCD : C ⊆ D := by
    have hCD' := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at hCD'
  have hCDstar : C ⊆ Dstar := by
    rw [hEq]
    exact hCD
  have hDstarI : Dstar ⊆ rt.I := hDstarD.trans hDI
  let hCI : C ⊆ rt.I := (rt.component_subset_I_sdiff hC).trans Finset.sdiff_subset
  obtain ⟨j, hj⟩ := (hJointC (c1 / 2) (by linarith)).exists
  have hsub : LeafCondition.xAssignEvent rt Dstar hDstarI (gstar j) ⊆
      LeafCondition.xAssignEvent rt C hCI (fun w c => gstar j w ⟨c.1, hCDstar c.2⟩) := by
    exact rt.xAssignEvent_subset_of_subset hCDstar hCI hDstarI (gstar j)
  have hleC := hj (fun w c => gstar j w ⟨c.1, hCDstar c.2⟩)
  have hposj := hpos j
  rw [rt.extendedLaw_expect_acceptedWeight_supportEvent_eq (B := S.B (f j))
      (hpos := S.hposAt (f j)) (hE := S.hEAt (f j)) (D := D) (hDI := hDI)
      (K := Kfun (f j)) (h := h (f j)) (δ := δ (f j)) (τ := τ) (c0 := c0)
      (hphase := hphase (f j)) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
      (hyB := hyB) (r1 := r1) (r2 := r2) (hn := S.hnAt (f j)) (ε := ε)
      (C := Dstar) (hCI := hDstarI) (g := gstar j)] at hposj
  have hmono := rt.acceptedMassWithEvent_mono (B := S.B (f j))
    (hpos := S.hposAt (f j)) (hE := S.hEAt (f j)) (D := D) (hDI := hDI)
    (K := Kfun (f j)) (h := h (f j)) (δ := δ (f j)) (τ := τ) (c0 := c0)
    (hphase := hphase (f j)) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
    (hyB := hyB) (r1 := r1) (r2 := r2) (hn := S.hnAt (f j)) (ε := ε)
    (S1 := LeafCondition.xAssignEvent rt Dstar hDstarI (gstar j))
    (S2 := LeafCondition.xAssignEvent rt C hCI (fun w c => gstar j w ⟨c.1, hCDstar c.2⟩))
    hsub
  change c1 ≤
    rt.acceptedMassWithEvent (B := S.B (f j)) (hpos := S.hposAt (f j))
      (hE := S.hEAt (f j)) (D := D) (hDI := hDI) (K := Kfun (f j))
      (h := h (f j)) (δ := δ (f j)) (τ := τ) (c0 := c0)
      (hphase := hphase (f j)) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
      (hyB := hyB) (r1 := r1) (r2 := r2) (hn := S.hnAt (f j)) (ε := ε)
      (LeafCondition.xAssignEvent rt Dstar hDstarI (gstar j)) at hposj
  change rt.acceptedMassWithEvent (B := S.B (f j)) (hpos := S.hposAt (f j))
      (hE := S.hEAt (f j)) (D := D) (hDI := hDI) (K := Kfun (f j))
      (h := h (f j)) (δ := δ (f j)) (τ := τ) (c0 := c0)
      (hphase := hphase (f j)) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
      (hyB := hyB) (r1 := r1) (r2 := r2) (hn := S.hnAt (f j)) (ε := ε)
      (LeafCondition.xAssignEvent rt C hCI (fun w c => gstar j w ⟨c.1, hCDstar c.2⟩)) ≤
    c1 / 2 at hleC
  linarith

end LeafRootedTree

end LeafCondition
