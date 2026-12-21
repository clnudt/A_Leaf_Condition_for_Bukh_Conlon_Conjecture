import LeafCondition.PhaseExtendedAcceptance

/-! # The normalized acceptance law

The paper's acceptance event is a coin event whose probability is the accepted
mass.  Here we package the accepted measure as a genuine probability law by
normalizing the density `extendedLaw.mass * acceptanceProduct`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The accepted-density of an extended sample: the extended-law mass times the
acceptance product evaluated at the sample's phase coordinates. -/
noncomputable def acceptedDensity
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (s : rt.ExtSample U Uset yI) : ℝ :=
  (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).mass s *
    rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1

/-- The total accepted mass of the whole extended sample space. -/
noncomputable def totalAcceptedMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) : ℝ :=
  ∑ s : rt.ExtSample U Uset yI,
    rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn s

/-- The normalized acceptance law, defined when the total accepted mass is
positive. -/
noncomputable def acceptedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn) :
    FinProb (rt.ExtSample U Uset yI) where
  mass s :=
    rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn s /
      rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn
  nonneg s := by
    apply div_nonneg
    · exact mul_nonneg (FinProb.mass_nonneg _ s)
        (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1
          (rt.phaseCoords D hDI s.1) s.1)
    · exact le_of_lt hZ
  sum_eq_one := by
    rw [← Finset.sum_div]
    change rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn /
      rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn = 1
    exact div_self (ne_of_gt hZ)

lemma acceptedLaw_prob
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    (S : Finset (rt.ExtSample U Uset yI)) :
    (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn hZ).prob S =
      (∑ s ∈ S, rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn s) /
        rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn := by
  unfold FinProb.prob acceptedLaw
  rw [Finset.sum_div]

lemma extendedAcceptedMass_mono_local
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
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
  classical
  let P := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn
  change (∑ s ∈ S, P.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) ≤
    (∑ s ∈ T, P.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1)
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun s _ _ =>
    mul_nonneg (FinProb.mass_nonneg _ s)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l s.1))

lemma extendedAcceptedMass_nonneg_local
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S : Finset (rt.ExtSample U Uset yI)) :
    0 ≤ rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l S := by
  classical
  let P := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn
  change 0 ≤ ∑ s ∈ S, P.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1
  exact Finset.sum_nonneg (fun s _ =>
    mul_nonneg (FinProb.mass_nonneg _ s)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l s.1))

set_option maxHeartbeats 1000000 in
lemma sum_extendedAcceptedMass_inter_liftedFiber
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (S : Finset (rt.ExtSample U Uset yI)) :
    (∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l
          (S ∩ rt.liftedFiber D hDI Uset yI l)) =
      ∑ s ∈ S, rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn s := by
  classical
  have hbiUnion : (Finset.univ : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).biUnion
      (fun l => S ∩ rt.liftedFiber D hDI Uset yI l) = S := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, hsl⟩
      exact (Finset.mem_inter.mp hsl).1
    · intro hs
      exact ⟨rt.phaseCoords D hDI s.1,
        Finset.mem_inter.mpr ⟨hs, (rt.mem_liftedFiber).mpr rfl⟩⟩
  calc
    (∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
        uI yI huU hyB r1 r2 hn l (S ∩ rt.liftedFiber D hDI Uset yI l))
        = ∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
            ∑ s ∈ S ∩ rt.liftedFiber D hDI Uset yI l,
            rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn s := by
          apply Finset.sum_congr rfl
          intro l _
          let P := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn
          change (∑ s ∈ S ∩ rt.liftedFiber D hDI Uset yI l,
              P.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) =
            ∑ s ∈ S ∩ rt.liftedFiber D hDI Uset yI l,
              P.mass s * rt.acceptanceProduct B hpos D hDI K h
                (rt.phaseCoords D hDI s.1) s.1
          apply Finset.sum_congr rfl
          intro s hs
          have hsl : s ∈ rt.liftedFiber D hDI Uset yI l := (Finset.mem_inter.mp hs).2
          have hcoord : rt.phaseCoords D hDI s.1 = l :=
            (rt.mem_liftedFiber.mp hsl)
          rw [hcoord]
    _ = ∑ s ∈ (Finset.univ : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).biUnion
          (fun l => S ∩ rt.liftedFiber D hDI Uset yI l),
          rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn s := by
          rw [Finset.sum_biUnion]
          intro l1 _ l2 _ hne
          change Disjoint (S ∩ rt.liftedFiber D hDI Uset yI l1)
            (S ∩ rt.liftedFiber D hDI Uset yI l2)
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          exact (Finset.disjoint_left.mp
            (rt.liftedFiber_disjoint (D := D) (hDI := hDI) (Uset := Uset)
              (yI := yI) hne))
            (Finset.mem_inter.mp hs1).2 (Finset.mem_inter.mp hs2).2
    _ = ∑ s ∈ S, rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn s := by
          rw [hbiUnion]

lemma totalAcceptedMass_eq_sum_extendedAcceptedMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn =
      ∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l) := by
  classical
  have hsum := rt.sum_extendedAcceptedMass_inter_liftedFiber B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn (S := Finset.univ)
  have h' : (∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l)) =
      ∑ s ∈ (Finset.univ : Finset (rt.ExtSample U Uset yI)),
        rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn s := by
    simpa only [Finset.univ_inter] using hsum
  rw [h']
  rfl

set_option maxHeartbeats 1000000 in
lemma totalAcceptedMass_ge_liftedAcceptedMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (S : Finset (rt.ExtSample U Uset yI)) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU
        uI yI huU hyB r1 r2 hn L S ≤
      rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn := by
  classical
  change (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
      uI yI huU hyB r1 r2 hn l (S ∩ rt.liftedFiber D hDI Uset yI l)) ≤
    rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn
  calc
    (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
        uI yI huU hyB r1 r2 hn l (S ∩ rt.liftedFiber D hDI Uset yI l))
        ≤ ∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
            uI yI huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l) := by
          apply Finset.sum_le_sum
          intro l _
          exact rt.extendedAcceptedMass_mono_local B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn l Finset.inter_subset_right
    _ ≤ ∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
          rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
          intro l _ _
          exact rt.extendedAcceptedMass_nonneg_local B hpos hE D hDI K h δ τ c0
            hphase hU uI yI huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l)
    _ = rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn := by
          rw [← rt.totalAcceptedMass_eq_sum_extendedAcceptedMass B hpos hE D hDI K h
            δ τ c0 hphase hU uI yI huU hyB r1 r2 hn]

lemma acceptedLaw_prob_extendedAcceptedMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    (S : Finset (rt.ExtSample U Uset yI)) :
    (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn hZ).prob S =
      (∑ l : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U),
          rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn l (S ∩ rt.liftedFiber D hDI Uset yI l)) /
        rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn := by
  rw [rt.acceptedLaw_prob]
  rw [← rt.sum_extendedAcceptedMass_inter_liftedFiber B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn S]

lemma totalAcceptedMass_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn ≤ 1 := by
  classical
  let P := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn
  change (∑ s : rt.ExtSample U Uset yI,
      P.mass s * rt.acceptanceProduct B hpos D hDI K h
        (rt.phaseCoords D hDI s.1) s.1) ≤ 1
  calc
    (∑ s : rt.ExtSample U Uset yI,
        P.mass s * rt.acceptanceProduct B hpos D hDI K h
          (rt.phaseCoords D hDI s.1) s.1)
        ≤ ∑ s : rt.ExtSample U Uset yI, P.mass s := by
          apply Finset.sum_le_sum
          intro s _
          exact mul_le_of_le_one_right (FinProb.mass_nonneg _ s)
            (rt.acceptanceProduct_le_one B hpos K h hphase.2.2.2.1
              (rt.phaseCoords D hDI s.1) s.1)
    _ = 1 := P.sum_mass

lemma totalAcceptedMass_pos_of_liftedAcceptedMass_pos
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (S : Finset (rt.ExtSample U Uset yI))
    (hposL : 0 < rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn L S) :
    0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn :=
  lt_of_lt_of_le hposL
    (rt.totalAcceptedMass_ge_liftedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn L S)

end LeafRootedTree

end LeafCondition
