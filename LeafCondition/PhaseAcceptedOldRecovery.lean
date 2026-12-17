import LeafCondition.PhaseFactorization
import LeafCondition.PhaseDefs
import LeafCondition.PhaseResampling
import LeafCondition.PhaseExtendedAcceptance
import LeafCondition.PhaseAcceptedUnselectedCombine

/-! # Accepted one-atom bound on a phase fiber

Combining the phase atom bound with the phase-event mean lower bound gives the
unnormalized accepted-mass one-atom bound
`acceptedMass(oneAtomEvent) ≤ (δ/τ) * acceptedMass(phaseFiber)`.  This is the
first step toward the accepted old-component recovery bound.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma acceptedMass_le_innerPhaseLaw_prob_of_set
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S : Finset (rt.Sample U)) :
    rt.acceptedMass B hpos hE D hDI K h l S ≤
      (rt.innerPhaseLaw B hpos hE D K).prob S := by
  classical
  unfold acceptedMass FinProb.prob
  apply Finset.sum_le_sum
  intro ω _
  calc
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω
        ≤ (rt.innerPhaseLaw B hpos hE D K).mass ω * 1 :=
          mul_le_mul_of_nonneg_left
            (rt.acceptanceProduct_le_one (D := D) (hDI := hDI) B hpos K h
              hphase.2.2.2.1 l ω)
            (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
    _ = (rt.innerPhaseLaw B hpos hE D K).mass ω := by ring

lemma acceptedMass_phaseFiber_eq_zero_of_prob_eq_zero
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF0 : (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) = 0) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) = 0 := by
  have hle := rt.acceptedMass_le_innerPhaseLaw_prob_of_set B hpos hE D hDI K h δ τ c0
    hphase l (rt.phaseFiber D hDI l)
  rw [hF0] at hle
  have hnonneg : 0 ≤ rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    unfold acceptedMass
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l ω)
  linarith

noncomputable def rootFiberWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) : ℝ :=
  ∏ r : ↥(rt.Rset D),
    (rt.blockDist B hpos D K x (Sum.inr r)).mass
      (rt.rootDBlocks D w r)

set_option maxHeartbeats 1000000 in
lemma sum_rootFiberWeight_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U) :
    (∑ w ∈ rt.rootFiber D hDI l, rt.rootFiberWeight B hpos D K x w) = 1 := by
  classical
  let g : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) → ℝ :=
    fun family => ∏ r : ↥(rt.Rset D),
      (rt.blockDist B hpos D K x (Sum.inr r)).mass
        (family (Sum.inr r))
  have hB : (∑ w ∈ rt.rootFiber D hDI l, rt.rootFiberWeight B hpos D K x w) =
      ∑ w ∈ rt.rootFiber D hDI l,
        g ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w) := by
    apply Finset.sum_congr rfl
    intro w _
    simp [rootFiberWeight, g, rootDBlocks]
  rw [hB, rt.sum_rootFiber_eq D hDI l g]
  simpa [g, rootBlockFamily] using rt.sum_rootD_product B hpos D K x

lemma rootFiberWeight_eq_of_mem_innerFiber
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {x x' : ↥rt.I → U}
    (hx : x ∈ rt.innerFiber D hDI l) (hx' : x' ∈ rt.innerFiber D hDI l)
    (w : ↥rt.R → U) :
    rt.rootFiberWeight B hpos D K x w = rt.rootFiberWeight B hpos D K x' w := by
  classical
  unfold rootFiberWeight
  apply Finset.prod_congr rfl
  intro r _
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R D r.2⟩
  have hrD : (rt.rootParent rRoot).1 ∈ D :=
    rt.rootParent_mem_of_mem_Rset (r := rRoot) r.2
  have heq : (rt.innerFunEquiv D hDI x).1 = (rt.innerFunEquiv D hDI x').1 := by
    rw [(rt.mem_innerFiber_iff_fst D hDI l x).mp hx,
      (rt.mem_innerFiber_iff_fst D hDI l x').mp hx']
  have hxp : x (rt.rootParent rRoot) = x' (rt.rootParent rRoot) := by
    change (rt.innerFunEquiv D hDI x).1 ⟨(rt.rootParent rRoot).1, hrD⟩ =
      (rt.innerFunEquiv D hDI x').1 ⟨(rt.rootParent rRoot).1, hrD⟩
    rw [heq]
  have hbx : rt.blockDist B hpos D K x (Sum.inr r) =
      (hostStep B hpos (x (rt.rootParent rRoot))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a) := rfl
  have hby : rt.blockDist B hpos D K x' (Sum.inr r) =
      (hostStep B hpos (x' (rt.rootParent rRoot))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a) := rfl
  rw [hbx, hby, hxp]

set_option maxHeartbeats 1500000 in
lemma phaseMass_prediction_factor
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    (hx : x ∈ rt.innerFiber D hDI l)
    (w : ↥rt.R → U) (hw : w ∈ rt.rootFiber D hDI l)
    (J : ↥(rt.components D)) (v : ↥J.1) (q : (↥rt.R → U) → U) :
    (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
        (∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) *
        (if ((rt.innerFunEquiv (U := U) D hDI x)).2 J v = q w then 1 else 0)
      =
      (rt.innerMassD B D x / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x w *
        ((∏ J' ∈ Finset.univ.erase J,
            rt.localPhaseWeight B hpos D hDI K l J'
                ((rt.innerFunEquiv (U := U) D hDI x).2 J') *
              rt.localTest h D hDI l J'
                ((rt.innerFunEquiv (U := U) D hDI x).2 J')) *
          (rt.localPhaseWeight B hpos D hDI K l J
              ((rt.innerFunEquiv (U := U) D hDI x).2 J) *
            rt.localTest h D hDI l J
              ((rt.innerFunEquiv (U := U) D hDI x).2 J) *
            (if (rt.innerFunEquiv (U := U) D hDI x).2 J v = q w then 1 else 0))) := by
  classical
  rw [rt.phaseMass_factor B hpos hE D K hDI x w,
    rt.phaseFactorD_eq_rootDBlocks B hpos D K x w]
  have hprod : (∏ J' : ↥(rt.components D),
        rt.phaseLocalJ B hpos D K J' x w) =
      ∏ J' : ↥(rt.components D),
        rt.localPhaseWeight B hpos D hDI K l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J') := by
    apply Finset.prod_congr rfl
    intro J' _
    exact rt.phaseLocalJ_eq_localPhaseWeight B hpos D hDI K l J' w hw x hx
  rw [hprod]
  have hprod_split : (∏ J' : ↥(rt.components D),
      rt.localPhaseWeight B hpos D hDI K l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J')) *
      (∏ J' : ↥(rt.components D),
        rt.localTest h D hDI l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J')) =
      ∏ J' : ↥(rt.components D),
        (rt.localPhaseWeight B hpos D hDI K l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J') *
          rt.localTest h D hDI l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J')) := by
    rw [Finset.prod_mul_distrib]
  have hF : (∏ J' : ↥(rt.components D),
        (rt.localPhaseWeight B hpos D hDI K l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J') *
          rt.localTest h D hDI l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J'))) =
      (rt.localPhaseWeight B hpos D hDI K l J (((rt.innerFunEquiv (U := U) D hDI x)).2 J) *
          rt.localTest h D hDI l J (((rt.innerFunEquiv (U := U) D hDI x)).2 J)) *
        (∏ J' ∈ Finset.univ.erase J,
          (rt.localPhaseWeight B hpos D hDI K l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J') *
            rt.localTest h D hDI l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J'))) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset ↥(rt.components D))
      (fun J' => rt.localPhaseWeight B hpos D hDI K l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J') *
        rt.localTest h D hDI l J' (((rt.innerFunEquiv (U := U) D hDI x)).2 J')) (Finset.mem_univ J)]
  have hreassoc : ((((rt.innerMassD B D x / (ecard B.G : ℝ)) *
        (∏ r : ↥(rt.Rset D),
          (rt.blockDist B hpos D K x (Sum.inr r)).mass (rt.rootDBlocks D w r))) *
        (∏ J' : ↥(rt.components D),
          rt.localPhaseWeight B hpos D hDI K l J'
            ((rt.innerFunEquiv (U := U) D hDI x).2 J'))) *
        (∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J'
            ((rt.innerFunEquiv (U := U) D hDI x).2 J'))) *
        (if ((rt.innerFunEquiv (U := U) D hDI x)).2 J v = q w then 1 else 0) =
      ((rt.innerMassD B D x / (ecard B.G : ℝ)) *
        (∏ r : ↥(rt.Rset D),
          (rt.blockDist B hpos D K x (Sum.inr r)).mass (rt.rootDBlocks D w r))) *
        ((∏ J' : ↥(rt.components D),
          rt.localPhaseWeight B hpos D hDI K l J'
            ((rt.innerFunEquiv (U := U) D hDI x).2 J')) *
          (∏ J' : ↥(rt.components D),
            rt.localTest h D hDI l J'
              ((rt.innerFunEquiv (U := U) D hDI x).2 J'))) *
        (if ((rt.innerFunEquiv (U := U) D hDI x)).2 J v = q w then 1 else 0) := by
          ring
  rw [hreassoc, hprod_split, hF]
  unfold rootFiberWeight
  ring

noncomputable def predWeight
    (h : rt.PhaseWeights U) (J0 : Finset V) (v : ↥J0) (a : U) :
    rt.PhaseWeights U :=
  fun J xJ wJ xB =>
    if hJ : J = J0 then
      h J xJ wJ xB * (if xJ (hJ.symm ▸ v) = a then 1 else 0)
    else h J xJ wJ xB

lemma localTest_predWeight_apply_self
    (h : rt.PhaseWeights U) (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J0 : Finset V) (v : ↥J0) (a : U)
    {J' : Finset V} (hJ' : J' ∈ rt.components D) (hJ'J0 : J' = J0)
    (zJ' : ↥J' → U) :
    rt.localTest (rt.predWeight h J0 v a) D hDI l ⟨J', hJ'⟩ zJ' =
      rt.localTest h D hDI l ⟨J', hJ'⟩ zJ' *
        (if zJ' (hJ'J0.symm ▸ v) = a then 1 else 0) := by
  unfold localTest predWeight
  simp [hJ'J0]

lemma localTest_predWeight_apply_other
    (h : rt.PhaseWeights U) (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J0 : Finset V) (v : ↥J0) (a : U)
    {J' : Finset V} (hJ' : J' ∈ rt.components D) (hJ'J0 : J' ≠ J0)
    (zJ' : ↥J' → U) :
    rt.localTest (rt.predWeight h J0 v a) D hDI l ⟨J', hJ'⟩ zJ' =
      rt.localTest h D hDI l ⟨J', hJ'⟩ zJ' := by
  unfold localTest predWeight
  simp [hJ'J0]

set_option maxHeartbeats 1000000 in
lemma phaseMass_localTest_factor
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    (hx : x ∈ rt.innerFiber D hDI l)
    (w : ↥rt.R → U) (hw : w ∈ rt.rootFiber D hDI l) :
    (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
        (∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) =
      (rt.innerMassD B D x / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x w *
        (∏ J' : ↥(rt.components D),
          rt.localPhaseWeight B hpos D hDI K l J'
              ((rt.innerFunEquiv (U := U) D hDI x).2 J') *
            rt.localTest h D hDI l J'
              ((rt.innerFunEquiv (U := U) D hDI x).2 J')) := by
  classical
  rw [rt.phaseMass_factor B hpos hE D K hDI x w,
    rt.phaseFactorD_eq_rootDBlocks B hpos D K x w]
  have hprod : (∏ J' : ↥(rt.components D),
        rt.phaseLocalJ B hpos D K J' x w) =
      ∏ J' : ↥(rt.components D),
        rt.localPhaseWeight B hpos D hDI K l J'
          ((rt.innerFunEquiv (U := U) D hDI x).2 J') := by
    apply Finset.prod_congr rfl
    intro J' _
    exact rt.phaseLocalJ_eq_localPhaseWeight B hpos D hDI K l J' w hw x hx
  rw [hprod, Finset.prod_mul_distrib]
  unfold rootFiberWeight
  ring

set_option maxHeartbeats 3000000 in
lemma sum_innerFiber_prediction_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x0 : ↥rt.I → U)
    (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (w : ↥rt.R → U) (hw : w ∈ rt.rootFiber D hDI l)
    (J : ↥(rt.components D)) (v : ↥J.1) (q : (↥rt.R → U) → U) :
    (∑ x ∈ rt.innerFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
          (∏ J' : ↥(rt.components D),
            rt.localTest h D hDI l J'
              ((rt.innerFunEquiv (U := U) D hDI x).2 J')) *
          (if (rt.innerFunEquiv (U := U) D hDI x).2 J v = q w then 1 else 0))
      =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x0 w *
        ((∏ J' ∈ Finset.univ.erase J,
            rt.localTotal B hpos D hDI K h l J') *
          rt.localAtom B hpos D hDI K h l J v (q w)) := by
  classical
  let F : (J' : ↥(rt.components D)) → (↥J'.1 → U) → ℝ :=
    fun J' zJ' =>
      rt.localPhaseWeight B hpos D hDI K l J' zJ' *
        rt.localTest h D hDI l J' zJ' *
        (if hJ' : J'.1 = J.1 then
          (if zJ' (hJ'.symm ▸ v) = q w then 1 else 0)
         else 1)
  have hFJ : ∀ (x : ↥rt.I → U),
      F J ((rt.innerFunEquiv (U := U) D hDI x).2 J) =
        rt.localPhaseWeight B hpos D hDI K l J
            ((rt.innerFunEquiv (U := U) D hDI x).2 J) *
          rt.localTest h D hDI l J
            ((rt.innerFunEquiv (U := U) D hDI x).2 J) *
          (if (rt.innerFunEquiv (U := U) D hDI x).2 J v = q w then 1 else 0) := by
    intro x
    simp only [F]
    simp
  have hFother : ∀ (x : ↥rt.I → U) (J' : ↥(rt.components D)), J' ≠ J →
      F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J') =
        rt.localPhaseWeight B hpos D hDI K l J'
            ((rt.innerFunEquiv (U := U) D hDI x).2 J') *
          rt.localTest h D hDI l J'
            ((rt.innerFunEquiv (U := U) D hDI x).2 J') := by
    intro x J' hne
    have hne' : J'.1 ≠ J.1 := fun h => hne (Subtype.ext h)
    simp only [F]
    rw [dif_neg hne']
    ring
  have hterm : ∀ x ∈ rt.innerFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
        (∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J'
            ((rt.innerFunEquiv (U := U) D hDI x).2 J')) *
        (if (rt.innerFunEquiv (U := U) D hDI x).2 J v = q w then 1 else 0)
      =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x0 w *
        (∏ J' : ↥(rt.components D),
          F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) := by
    intro x hx
    rw [rt.phaseMass_prediction_factor B hpos hE D hDI K h l x hx w hw J v q]
    rw [rt.innerMassD_eq_on_innerFiber B hx hx0,
      rt.rootFiberWeight_eq_of_mem_innerFiber B hpos D hDI K hx hx0 w]
    congr 1
    have hFprod : (∏ J' : ↥(rt.components D),
        F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) =
        (∏ J' ∈ Finset.univ.erase J,
          (rt.localPhaseWeight B hpos D hDI K l J'
              ((rt.innerFunEquiv (U := U) D hDI x).2 J') *
            rt.localTest h D hDI l J'
              ((rt.innerFunEquiv (U := U) D hDI x).2 J'))) *
          (rt.localPhaseWeight B hpos D hDI K l J
              ((rt.innerFunEquiv (U := U) D hDI x).2 J) *
            rt.localTest h D hDI l J
              ((rt.innerFunEquiv (U := U) D hDI x).2 J) *
            (if (rt.innerFunEquiv (U := U) D hDI x).2 J v = q w then 1 else 0)) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset ↥(rt.components D))
        (fun J' => F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J'))
        (Finset.mem_univ J)]
      rw [hFJ x]
      have hother : (∏ J' ∈ Finset.univ.erase J,
          F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) =
          ∏ J' ∈ Finset.univ.erase J,
            (rt.localPhaseWeight B hpos D hDI K l J'
                ((rt.innerFunEquiv (U := U) D hDI x).2 J') *
              rt.localTest h D hDI l J'
                ((rt.innerFunEquiv (U := U) D hDI x).2 J')) := by
        apply Finset.prod_congr rfl
        intro J' hJ'
        have hne : J' ≠ J := (Finset.mem_erase.mp hJ').1
        exact hFother x J' hne
      rw [hother]
      ring
    rw [← hFprod]
  rw [Finset.sum_congr rfl (fun x hx => hterm x hx)]
  have hsumF : (∑ x ∈ rt.innerFiber D hDI l,
      ∏ J' : ↥(rt.components D),
        F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) =
      ∏ J' : ↥(rt.components D),
        ∑ zJ' : ↥J'.1 → U, F J' zJ' :=
    rt.sum_innerFiber_prod D hDI l F
  have hprodS : (∏ J' : ↥(rt.components D),
      ∑ zJ' : ↥J'.1 → U, F J' zJ') =
      (∏ J' ∈ Finset.univ.erase J,
        rt.localTotal B hpos D hDI K h l J') *
      rt.localAtom B hpos D hDI K h l J v (q w) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset ↥(rt.components D))
      (fun J' => ∑ zJ' : ↥J'.1 → U, F J' zJ') (Finset.mem_univ J)]
    have hJsum : (∑ zJ : ↥J.1 → U, F J zJ) =
        rt.localAtom B hpos D hDI K h l J v (q w) := by
      unfold localAtom
      apply Finset.sum_congr rfl
      intro zJ _
      simp only [F]
      simp
    have hother : (∏ J' ∈ Finset.univ.erase J,
        ∑ zJ' : ↥J'.1 → U, F J' zJ') =
        ∏ J' ∈ Finset.univ.erase J,
          rt.localTotal B hpos D hDI K h l J' := by
      apply Finset.prod_congr rfl
      intro J' hJ'
      have hne : J' ≠ J := (Finset.mem_erase.mp hJ').1
      have hne' : J'.1 ≠ J.1 := fun h => hne (Subtype.ext h)
      unfold localTotal
      apply Finset.sum_congr rfl
      intro zJ' _
      simp only [F]
      rw [dif_neg hne']
      ring
    rw [hJsum, hother]
    ring
  have hfactor : (∑ x ∈ rt.innerFiber D hDI l,
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x0 w *
        (∏ J' : ↥(rt.components D),
          F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J'))) =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x0 w *
        (∑ x ∈ rt.innerFiber D hDI l,
          ∏ J' : ↥(rt.components D),
            F J' ((rt.innerFunEquiv (U := U) D hDI x).2 J')) := by
    rw [Finset.mul_sum]
  rw [hfactor, hsumF, hprodS]

set_option maxHeartbeats 3000000 in
lemma acceptedMass_phaseFiber_prediction_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x0 : ↥rt.I → U)
    (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (J : ↥(rt.components D)) (v : ↥J.1) (q : (↥rt.R → U) → U)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent J.2 (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J.1) J.2
      (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)) :
    rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l ∩ Finset.univ.filter (fun ω : rt.Sample U =>
        rt.localX J.2 ω v = q ω.2))
    ≤ (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  have hterm : ∀ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω =
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        ∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J' ((e ω.1).2 J') := by
    rintro ⟨x, w⟩ hω
    rw [rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x w]
    unfold acceptanceProductOfInner
    rfl
  have hxJ : ∀ (x : ↥rt.I → U) (w : ↥rt.R → U),
      rt.localX J.2 (x, w) v = (e x).2 J v := by
    intro x w
    change x ⟨v.1, rt.component_subset_I J.2 v.2⟩ = (e x).2 J v
    rw [rt.innerFunEquiv_snd]
  have hdouble : rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l ∩ Finset.univ.filter (fun ω : rt.Sample U =>
        rt.localX J.2 ω v = q ω.2)) =
      ∑ x ∈ rt.innerFiber D hDI l, ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
          (∏ J' : ↥(rt.components D),
            rt.localTest h D hDI l J' ((e x).2 J')) *
          (if (e x).2 J v = q w then 1 else 0) := by
    have hset : rt.phaseFiber D hDI l ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX J.2 ω v = q ω.2) =
        (rt.phaseFiber D hDI l).filter (fun ω : rt.Sample U =>
          rt.localX J.2 ω v = q ω.2) := by
      ext ω
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∑ ω ∈ rt.phaseFiber D hDI l ∩ Finset.univ.filter
        (fun ω : rt.Sample U => rt.localX J.2 ω v = q ω.2),
        (rt.innerPhaseLaw B hpos hE D K).mass ω *
          rt.acceptanceProduct B hpos D hDI K h l ω) = _
    rw [hset, Finset.sum_filter]
    have hstep : ∀ ω ∈ rt.phaseFiber D hDI l,
        (if rt.localX J.2 ω v = q ω.2 then
          (rt.innerPhaseLaw B hpos hE D K).mass ω *
            rt.acceptanceProduct B hpos D hDI K h l ω else 0)
        =
        ((rt.innerPhaseLaw B hpos hE D K).mass ω *
          (∏ J' : ↥(rt.components D),
            rt.localTest h D hDI l J' ((e ω.1).2 J'))) *
          (if (e ω.1).2 J v = q ω.2 then 1 else 0) := by
      intro ω hω
      by_cases hc : rt.localX J.2 ω v = q ω.2
      · have hc' : (e ω.1).2 J v = q ω.2 := by
          have := hxJ ω.1 ω.2
          rw [← this]
          exact hc
        simp [hc, hc', hterm ω hω]
      · have hc' : (e ω.1).2 J v ≠ q ω.2 := by
          intro h
          apply hc
          rw [hxJ ω.1 ω.2]
          exact h
        simp [hc, hc']
    rw [Finset.sum_congr rfl hstep]
    rw [rt.sum_phaseFiber D hDI l (fun ω =>
      ((rt.innerPhaseLaw B hpos hE D K).mass ω *
        (∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J' ((e ω.1).2 J'))) *
        (if (e ω.1).2 J v = q ω.2 then 1 else 0))]
  rw [hdouble]
  have hswap : (∑ x ∈ rt.innerFiber D hDI l, ∑ w ∈ rt.rootFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
        (∏ J' : ↥(rt.components D),
          rt.localTest h D hDI l J' ((e x).2 J')) *
        (if (e x).2 J v = q w then 1 else 0)) =
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          rt.rootFiberWeight B hpos D K x0 w *
          ((∏ J' ∈ Finset.univ.erase J,
              rt.localTotal B hpos D hDI K h l J') *
            rt.localAtom B hpos D hDI K h l J v (q w)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    exact rt.sum_innerFiber_prediction_eq B hpos hE D hDI K h l x0 hx0 w hw J v q
  rw [hswap]
  have hpull : (∑ w ∈ rt.rootFiber D hDI l,
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        rt.rootFiberWeight B hpos D K x0 w *
        ((∏ J' ∈ Finset.univ.erase J,
            rt.localTotal B hpos D hDI K h l J') *
          rt.localAtom B hpos D hDI K h l J v (q w))) =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        (∏ J' ∈ Finset.univ.erase J,
          rt.localTotal B hpos D hDI K h l J') *
        (∑ w ∈ rt.rootFiber D hDI l,
          rt.rootFiberWeight B hpos D K x0 w *
            rt.localAtom B hpos D hDI K h l J v (q w)) := by
    have h1 : (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          rt.rootFiberWeight B hpos D K x0 w *
          ((∏ J' ∈ Finset.univ.erase J,
              rt.localTotal B hpos D hDI K h l J') *
            rt.localAtom B hpos D hDI K h l J v (q w))) =
        ∑ w ∈ rt.rootFiber D hDI l,
          ((rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
            (∏ J' ∈ Finset.univ.erase J,
              rt.localTotal B hpos D hDI K h l J')) *
            (rt.rootFiberWeight B hpos D K x0 w *
              rt.localAtom B hpos D hDI K h l J v (q w)) := by
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [h1, ← Finset.mul_sum]
  rw [hpull]
  have hl : l ∈ rt.localCoords D hDI J
      (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
    simp [localCoords]
  have hatom : ∀ w : ↥rt.R → U,
      rt.localAtom B hpos D hDI K h l J v (q w) ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J := by
    intro w
    exact rt.localAtom_weight_le B hpos hE D hDI K h δ τ c0 hphase
      (J := J.1) (hJ := J.2) (wJ := rt.lRootJ D hDI l J)
      (xB := rt.lLocalB D hDI l J) l hl hprob hmean v (q w)
  have hBnonneg : ∀ w : ↥rt.R → U,
      0 ≤ rt.rootFiberWeight B hpos D K x0 w := by
    intro w
    unfold rootFiberWeight
    apply Finset.prod_nonneg
    intro r _
    exact FinProb.mass_nonneg (rt.blockDist B hpos D K x0 (Sum.inr r))
      (rt.rootDBlocks D w r)
  have hsumB : (∑ w ∈ rt.rootFiber D hDI l,
      rt.rootFiberWeight B hpos D K x0 w) = 1 :=
    rt.sum_rootFiberWeight_eq_one B hpos hE D hDI K l x0
  have hbound : (∑ w ∈ rt.rootFiber D hDI l,
      rt.rootFiberWeight B hpos D K x0 w *
        rt.localAtom B hpos D hDI K h l J v (q w)) ≤
      (δ / τ) * rt.localTotal B hpos D hDI K h l J := by
    calc
      (∑ w ∈ rt.rootFiber D hDI l,
          rt.rootFiberWeight B hpos D K x0 w *
            rt.localAtom B hpos D hDI K h l J v (q w))
          ≤ ∑ w ∈ rt.rootFiber D hDI l,
              rt.rootFiberWeight B hpos D K x0 w *
                ((δ / τ) * rt.localTotal B hpos D hDI K h l J) := by
            apply Finset.sum_le_sum
            intro w _
            exact mul_le_mul_of_nonneg_left (hatom w) (hBnonneg w)
      _ = (δ / τ) * rt.localTotal B hpos D hDI K h l J *
            (∑ w ∈ rt.rootFiber D hDI l,
              rt.rootFiberWeight B hpos D K x0 w) := by
            have hcomm : ∀ w : ↥rt.R → U,
                rt.rootFiberWeight B hpos D K x0 w *
                  ((δ / τ) * rt.localTotal B hpos D hDI K h l J) =
                ((δ / τ) * rt.localTotal B hpos D hDI K h l J) *
                  rt.rootFiberWeight B hpos D K x0 w := by
              intro w
              ring
            simp_rw [hcomm]
            rw [← Finset.mul_sum]
      _ = (δ / τ) * rt.localTotal B hpos D hDI K h l J := by
            rw [hsumB, mul_one]
  have hprod : (∏ J' ∈ Finset.univ.erase J,
      rt.localTotal B hpos D hDI K h l J') *
      rt.localTotal B hpos D hDI K h l J =
      ∏ J' : ↥(rt.components D),
        rt.localTotal B hpos D hDI K h l J' :=
    Finset.prod_erase_mul (Finset.univ : Finset ↥(rt.components D))
      (fun J' => rt.localTotal B hpos D hDI K h l J') (Finset.mem_univ J)
  have hlocalTotal_nonneg : ∀ J' : ↥(rt.components D),
      0 ≤ rt.localTotal B hpos D hDI K h l J' := by
    intro J'
    unfold localTotal
    apply Finset.sum_nonneg
    intro zJ _
    exact mul_nonneg (rt.localPhaseWeight_nonneg B hpos D hDI K l J' zJ)
      (rt.localTest_nonneg B h hphase.2.2.2.1 l J' zJ)
  have hA0 : 0 ≤ rt.innerMassD B D x0 / (ecard B.G : ℝ) :=
    div_nonneg (rt.innerMassD_nonneg B hpos D x0) (Nat.cast_nonneg _)
  have hProdOther : 0 ≤ (∏ J' ∈ Finset.univ.erase J,
      rt.localTotal B hpos D hDI K h l J') :=
    Finset.prod_nonneg (fun J' _ => hlocalTotal_nonneg J')
  rw [rt.acceptedMass_phaseFiber_factor B hpos hE D hDI K h l x0 hx0]
  calc
    (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        (∏ J' ∈ Finset.univ.erase J,
          rt.localTotal B hpos D hDI K h l J') *
        (∑ w ∈ rt.rootFiber D hDI l,
          rt.rootFiberWeight B hpos D K x0 w *
            rt.localAtom B hpos D hDI K h l J v (q w))
        ≤
        (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          (∏ J' ∈ Finset.univ.erase J,
            rt.localTotal B hpos D hDI K h l J') *
          ((δ / τ) * rt.localTotal B hpos D hDI K h l J) := by
          exact mul_le_mul_of_nonneg_left hbound (mul_nonneg hA0 hProdOther)
    _ = (δ / τ) * ((rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          ((∏ J' ∈ Finset.univ.erase J,
            rt.localTotal B hpos D hDI K h l J') *
            rt.localTotal B hpos D hDI K h l J)) := by
          ring
    _ = (δ / τ) * ((rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          ∏ J' : ↥(rt.components D),
            rt.localTotal B hpos D hDI K h l J') := by
          rw [hprod]

set_option maxHeartbeats 3000000 in
lemma acceptedMass_phaseEvent_prediction_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (J : ↥(rt.components D)) (v : ↥J.1) (q : (↥rt.R → U) → U) :
    (∑ l ∈ (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI),
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX J.2 ω v = q ω.2)))
    ≤ δ / τ := by
  classical
  let P := (rt.phaseEvent B hpos hE D hDI K h τ).image (rt.phaseCoords D hDI)
  let pred : Finset (rt.Sample U) :=
    Finset.univ.filter (fun ω : rt.Sample U => rt.localX J.2 ω v = q ω.2)
  change (∑ l ∈ P,
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ pred))
      ≤ δ / τ
  have hper : ∀ l ∈ P,
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ pred)
      ≤ (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro l hl
    obtain ⟨ω0, hω0event, hlc⟩ := Finset.mem_image.mp hl
    have hω0fiber : ω0 ∈ rt.phaseFiber D hDI l := by
      exact rt.mem_phaseFiber.mpr hlc
    have hpred0 := (Finset.mem_filter.mp hω0event).2
    have hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J.1) J.2
        (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
      have hm := hpred0.2 J.1 J.2
      have hW := rt.localW_of_phaseFiber hω0fiber J
      have hB := rt.localB_of_phaseFiber hω0fiber J
      simpa [hW, hB] using hm
    have hnonneg : ∀ S : Finset (rt.Sample U),
        0 ≤ rt.acceptedMass B hpos hE D hDI K h l S := by
      intro S
      delta acceptedMass
      apply Finset.sum_nonneg
      intro ω _
      exact mul_nonneg (FinProb.mass_nonneg (rt.innerPhaseLaw B hpos hE D K) ω)
        (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l ω)
    by_cases hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.phaseFiber D hDI l)
    · have hl_local : l ∈ rt.localCoords D hDI J
          (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
        simp [localCoords]
      have hsub : rt.phaseFiber D hDI l ⊆
          rt.localEvent J.2 (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
        intro ω hω
        rw [rt.localEvent_eq_biUnion_phaseFiber D hDI J
          (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)]
        exact Finset.mem_biUnion.mpr ⟨l, hl_local, hω⟩
      have hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.localEvent J.2 (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)) :=
        lt_of_lt_of_le hF ((rt.innerPhaseLaw B hpos hE D K).prob_mono hsub)
      have hne : (rt.phaseFiber D hDI l).Nonempty := by
        by_contra hne
        have hempty : rt.phaseFiber D hDI l = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty] at hF
        simp at hF
      obtain ⟨ω1, hω1⟩ := hne
      have hx1 : ω1.1 ∈ rt.innerFiber D hDI l := by
        have hmem := hω1
        rw [rt.phaseFiber_eq_product] at hmem
        exact (Finset.mem_product.mp hmem).1
      exact rt.acceptedMass_phaseFiber_prediction_le B hpos hE D hDI K h δ τ c0
        hphase l ω1.1 hx1 J v q hprob hmean
    · have hF0 : (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.phaseFiber D hDI l) = 0 :=
        le_antisymm (le_of_not_gt hF)
          ((rt.innerPhaseLaw B hpos hE D K).prob_nonneg _)
      have hB0 : rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) = 0 := by
        apply le_antisymm
        · calc
            rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
                ≤ (rt.innerPhaseLaw B hpos hE D K).prob
                    (rt.phaseFiber D hDI l) :=
                  rt.acceptedMass_le_innerPhaseLaw_prob_of_set B hpos hE D hDI K h δ τ
                    c0 hphase l (rt.phaseFiber D hDI l)
            _ = 0 := hF0
        · exact hnonneg (rt.phaseFiber D hDI l)
      have hA0 : rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l ∩ pred) = 0 := by
        apply le_antisymm
        · calc
            rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ pred)
                ≤ (rt.innerPhaseLaw B hpos hE D K).prob
                    (rt.phaseFiber D hDI l ∩ pred) :=
                  rt.acceptedMass_le_innerPhaseLaw_prob_of_set B hpos hE D hDI K h δ τ
                    c0 hphase l (rt.phaseFiber D hDI l ∩ pred)
            _ ≤ (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) :=
                  (rt.innerPhaseLaw B hpos hE D K).prob_mono (Finset.inter_subset_left)
            _ = 0 := hF0
        · exact hnonneg (rt.phaseFiber D hDI l ∩ pred)
      rw [hA0, hB0, mul_zero]
  have hsumper : (∑ l ∈ P,
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ pred))
      ≤ (δ / τ) * (∑ l ∈ P,
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    exact hper l hl
  have hsumB : (∑ l ∈ P,
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) ≤ 1 := by
    let Q : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
      (Finset.univ : Finset (rt.Sample U)).image (rt.phaseCoords D hDI)
    have hdisj : ∀ l1 ∈ Q, ∀ l2 ∈ Q, l1 ≠ l2 →
        Disjoint (rt.phaseFiber D hDI l1) (rt.phaseFiber D hDI l2) := by
      intro l1 _ l2 _ hne
      exact rt.phaseFiber_disjoint hne
    have hfull : (∑ l ∈ Q,
        (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l)) = 1 := by
      delta FinProb.prob
      rw [← Finset.sum_biUnion hdisj]
      have hunion : Q.biUnion (fun l => rt.phaseFiber D hDI l) = Finset.univ := by
        ext ω
        constructor
        · intro _
          exact Finset.mem_univ ω
        · intro _
          refine Finset.mem_biUnion.mpr ⟨rt.phaseCoords D hDI ω, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
          · exact rt.mem_phaseFiber.mpr rfl
      rw [hunion]
      exact (rt.innerPhaseLaw B hpos hE D K).sum_mass
    calc
      (∑ l ∈ P,
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l))
          ≤ ∑ l ∈ P, (rt.innerPhaseLaw B hpos hE D K).prob
              (rt.phaseFiber D hDI l) := by
            apply Finset.sum_le_sum
            intro l _
            exact rt.acceptedMass_le_innerPhaseLaw_prob_of_set B hpos hE D hDI K h δ τ
              c0 hphase l (rt.phaseFiber D hDI l)
      _ ≤ ∑ l ∈ Q,
            (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro l hl
              rcases Finset.mem_image.mp hl with ⟨ω, hω, rfl⟩
              exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
            · intro l _ _
              exact (rt.innerPhaseLaw B hpos hE D K).prob_nonneg _
      _ = 1 := hfull
  have hδτ : 0 ≤ δ / τ := div_nonneg hphase.2.2.1 (le_of_lt hphase.1)
  calc
    (∑ l ∈ P,
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l ∩ pred))
        ≤ (δ / τ) * (∑ l ∈ P,
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) := hsumper
    _ ≤ (δ / τ) * 1 := by
          exact mul_le_mul_of_nonneg_left hsumB hδτ
    _ = δ / τ := mul_one _

set_option maxHeartbeats 2000000 in
lemma acceptedMass_oneAtomEvent_le_of_phase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hl : l ∈ rt.localCoords D hDI ⟨J, hJ⟩ wJ xB)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J' : ↥(rt.components D),
      0 < ∑ zJ' : ↥J'.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J' zJ' *
          rt.localTest h D hDI l J' zJ')
    (v : ↥J) (a : U) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.oneAtomEvent D hDI l ⟨J, hJ⟩ v a)
      ≤ (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l
          (rt.phaseFiber D hDI l) := by
  classical
  have hAtomJ := rt.localAtom_weight_le B hpos hE D hDI K h δ τ c0 hphase hJ wJ xB
    l hl hprob hmean v a
  have hAtomJ' : rt.localAtom B hpos D hDI K h l ⟨J, hJ⟩ v a ≤
      (δ / τ) * rt.localTotal B hpos D hDI K h l ⟨J, hJ⟩ := by
    simpa [localAtom, localTotal] using hAtomJ
  have hratio := rt.phaseFiber_oneAtom_prob_le B hpos hE D hDI K h δ τ l hF hTpos
    ⟨J, hJ⟩ v a hAtomJ'
  have hb_nonneg : 0 ≤ rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l) := by
    unfold acceptedMass
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l ω)
  by_cases hb0 : rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l) = 0
  · have hsub : rt.oneAtomEvent D hDI l ⟨J, hJ⟩ v a ⊆
        rt.phaseFiber D hDI l := Finset.filter_subset _ _
    have hmono : rt.acceptedMass B hpos hE D hDI K h l
          (rt.oneAtomEvent D hDI l ⟨J, hJ⟩ v a) ≤
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
      unfold acceptedMass
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ =>
        mul_nonneg (FinProb.mass_nonneg _ ω)
          (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l ω))
    rw [hb0] at hmono ⊢
    simpa using hmono
  · have hbpos : 0 < rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l) :=
      lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    exact (div_le_iff₀ hbpos).mp hratio

set_option maxHeartbeats 1000000 in
lemma acceptedAtomMass_acceptanceEvent_le_phaseEvent_sample
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (ε : ℝ)
    (v : ↥rt.I) (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn
        (rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB) v q
      ≤
      rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn
        ((Finset.univ : Finset (rt.ExtSample U Uset yI)).filter
          (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ)) v q := by
  classical
  apply rt.acceptedAtomMass_mono B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn ?_ v q
  intro s hs
  have hs' := (Finset.mem_filter.mp hs).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.1⟩

end LeafRootedTree

end LeafCondition
