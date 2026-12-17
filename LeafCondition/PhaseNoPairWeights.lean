import LeafCondition.PhaseNoPairMarginal
import LeafCondition.PhaseNewWeights

/-! # No-selected-pair local weight estimates

These are the `newRootKernelMarginal` analogues of the selected-pair local
weight/subatom estimates.  They use the no-selected-pair marginal identities
from `PhaseNoPairMarginal`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma newLocalWeight_condExpect_eq_newRootKernelMarginal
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).condExpect
        (rt.localEvent hJ wJ xB)
      (fun ω => rt.newLocalWeight B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      =
      condProb (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn)
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.localEvent hJ wJ xB)) H := by
  exact rt.newLocalWeight_condExpect_eq B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn D' H
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
    (rt.innerPhaseLaw_localCoord_extendedLaw_newRootKernelMarginal
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
      hyD' hr1 hr2 J hJ) wJ xB

lemma newLocalWeight_subatom_projection_newRootKernelMarginal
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    (rt.innerPhaseLaw B hpos hE D'
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).condExpect
        (rt.localEvent hJ wJ xB)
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
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
    (rt.innerPhaseLaw_localCoord_extendedLaw_newRootKernelMarginal
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
      hyD' hr1 hr2 J hJ) wJ xB v a

lemma newLocalAtomExpectation_newPhase_eq_condAtom_newRootKernelMarginal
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    rt.newLocalAtomExpectation B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelMarginal B hpos hn D J K))
        hJ wJ xB v a
      =
      rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H hJ wJ xB v a :=
  rt.newLocalWeight_subatom_projection_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 H hJ wJ xB v a

lemma newLocalT_le_condAtomMaxSum_newRootKernelMarginal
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
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
        D' H
        (rt.innerPhaseLaw B hpos hE D'
          (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ wJ xB
      ≤ rt.newLocalCondAtomMaxSum B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' H hJ wJ xB := by
  classical
  unfold newLocalT
  apply Finset.sup'_le
  intro p hp
  have hAtom := rt.newLocalAtomExpectation_newPhase_eq_condAtom_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 H hJ wJ xB p.1 p.2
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

set_option maxHeartbeats 2000000 in
lemma newLocalT_expect_le_newRootKernelMarginal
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
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)).expect (fun ω =>
        rt.newLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
          D' H
          (rt.innerPhaseLaw B hpos hE D'
            (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
          (rt.localW J ω) (rt.localB J ω))
      ≤ (Fintype.card ↥J : ℝ) * η := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let p' := rt.innerPhaseLaw B hpos hE D'
    (fun J => rt.newRootKernelMarginal B hpos hn D J K)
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
  have hcoord := rt.innerPhaseLaw_condCoord_eq_extendedLaw_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 J hJ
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
            (rt.newLocalT_le_condAtomMaxSum_newRootKernelMarginal B hpos hE D hDI
              K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD'
              hr1 hr2 H hJ z.1 z.2) (p.prob_nonneg _)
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
                  rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                    huU hyB r1 r2 hn D' H hJ z.1 z.2 v
                    (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                      huU hyB r1 r2 hn D' H hJ z.1 z.2 v)) =
                ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U), ∑ v : ↥J,
                  p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
                    Wext s = z)) *
                  rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                    huU hyB r1 r2 hn D' H hJ z.1 z.2 v
                    (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                      huU hyB r1 r2 hn D' H hJ z.1 z.2 v) := by
              apply Finset.sum_congr rfl
              intro z _
              rw [Finset.mul_sum]
            _ = ∑ v : ↥J, ∑ z : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
                  p.prob (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
                    Wext s = z)) *
                  rt.newLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                    huU hyB r1 r2 hn D' H hJ z.1 z.2 v
                    (rt.newLocalArgmaxCond B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                      huU hyB r1 r2 hn D' H hJ z.1 z.2 v) := by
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

set_option maxHeartbeats 2000000 in
lemma newLocalT_gt_prob_le_newRootKernelMarginal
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
              (fun J => rt.newRootKernelMarginal B hpos hn D J K)) hJ
            (rt.localW J s.1) (rt.localB J s.1) > δ'))
      ≤ (Fintype.card ↥J : ℝ) * η / δ' := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  let p' := rt.innerPhaseLaw B hpos hE D'
    (fun J => rt.newRootKernelMarginal B hpos hn D J K)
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
  have hprob := rt.innerPhaseLaw_prob_condCoord_eq_extendedLaw_newRootKernelMarginal
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR
    hyD' hr1 hr2 J hJ Bf
  have hB : Finset.univ.filter (fun ω : rt.Sample U => W ω ∈ Bf) =
      Finset.univ.filter (fun ω : rt.Sample U => f ω > δ') := by
    ext ω
    simp [Bf, W, f]
  have hmarkov := FinProb.prob_gt_le_expect_div p' (f := f)
    (fun ω => rt.newLocalT_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' H p' hJ (rt.localW J ω) (rt.localB J ω)) hδ'
  have hT := rt.newLocalT_expect_le_newRootKernelMarginal B hpos hE D hDI K h δ τ
    c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 H hJ η hUnsel hArg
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

end LeafRootedTree

end LeafCondition
