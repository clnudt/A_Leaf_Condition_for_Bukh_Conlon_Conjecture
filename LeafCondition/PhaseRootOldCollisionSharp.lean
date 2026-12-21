import LeafCondition.PhaseFactorization
import LeafCondition.ComponentPartition
import LeafCondition.PhaseCollisionBounds

/-! # Sharp collision bound for the new-root/old-root event

The existing bound `newRootOldCollision_acceptMass_le` sums over the host value
`a` in `NewRootOldIndex` and bounds each summand by the whole phase-fibre mass,
which introduces a factor `|U|`.  Here we use the partition of the phase fibre
by `X_v = a` to absorb the sum over `a`, obtaining a bound whose only factor is
the tree quantity `|Rset D| * |I \ D|`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma sum_acceptedMass_oneAtomEvent (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) :
    (∑ a : U, rt.acceptedMass B hpos hE D hDI K h l
        (rt.oneAtomEvent D hDI l J v a)) =
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  unfold acceptedMass oneAtomEvent
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  have hsingle : (∑ a : U,
      (if rt.localX J.2 ω v = a then
        (rt.innerPhaseLaw B hpos hE D K).mass ω *
          rt.acceptanceProduct B hpos D hDI K h l ω
      else 0)) =
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω := by
    rw [Finset.sum_eq_single (rt.localX J.2 ω v)]
    · simp
    · intro b _ hb
      have hne : rt.localX J.2 ω v ≠ b := by
        intro h
        exact hb h.symm
      rw [if_neg hne]
    · intro h
      simp at h
  exact hsingle

lemma sum_card_components (D : Finset V) :
    (∑ J ∈ rt.components D, J.card) = (rt.I \ D).card := by
  classical
  rw [← rt.biUnion_components D]
  rw [Finset.card_biUnion]
  · rfl
  · intro J1 hJ1 J2 hJ2 hne
    change Disjoint J1 J2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (rt.component_eq_of_mem_inter hJ1 hJ2 hx1 hx2)

lemma sum_card_components_type (D : Finset V) :
    (∑ J : ↥(rt.components D), (Fintype.card ↥(J.1) : ℝ)) =
      ((rt.I \ D).card : ℝ) := by
  classical
  have h := Finset.sum_coe_sort (s := rt.components D)
    (f := fun J : Finset V => (J.card : ℝ))
  calc
    (∑ J : ↥(rt.components D), (Fintype.card ↥(J.1) : ℝ))
        = ∑ J : ↥(rt.components D), ((J.1).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro J _
          simp
    _ = ∑ J ∈ rt.components D, (J.card : ℝ) := h
    _ = ((rt.I \ D).card : ℝ) := by
          exact_mod_cast rt.sum_card_components D

set_option maxHeartbeats 1000000 in
/-- The sharp new-root/old-root collision bound: the collision accepted mass is
at most `|Rset D| * |I \ D| * (κ / d)` times the accepted mass of the phase
fibre, with no dependence on the host cardinality. -/
lemma newRootOldCollision_acceptMass_le_tree (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.newRootOldCollisionEvent D hDI l) ≤
      ((rt.Rset D).card : ℝ) * (((rt.I \ D).card : ℝ)) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  classical
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hunion := weighted_biUnion_le w hw
    (Finset.univ : Finset (rt.NewRootOldIndex (U := U) D))
    (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2))
  have hLHS : rt.acceptedMass B hpos hE D hDI K h l
      (rt.newRootOldCollisionEvent D hDI l) =
      ∑ x ∈ rt.newRootOldCollisionEvent D hDI l, w x := rfl
  have hterm : ∀ p : rt.NewRootOldIndex (U := U) D,
      (∑ x ∈ (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2), w x) ≤
        (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l
            (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2) := by
    intro p
    exact rt.acceptedMass_newRootBlock_and_oneAtom_le B hpos hE D hDI K h hsupp
      l x0 hx0 p.1 p.2.1 p.2.2.1 p.2.2.2 hNr hn
  have hsum : (∑ p : rt.NewRootOldIndex (U := U) D,
      (∑ x ∈ (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2), w x)) ≤
      ∑ p : rt.NewRootOldIndex (U := U) D,
        (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l
            (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2) := by
    exact Finset.sum_le_sum fun p _ => hterm p
  have hcard : (∑ p : rt.NewRootOldIndex (U := U) D,
      (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l
          (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2)) =
      ((rt.Rset D).card : ℝ) * (((rt.I \ D).card : ℝ)) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp_rw [rt.sum_acceptedMass_oneAtomEvent]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsumJ : (∑ x : ↥(rt.components D),
        (Fintype.card ↥(x.1) : ℝ) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) =
        ((rt.I \ D).card : ℝ) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
      rw [← Finset.sum_mul]
      rw [rt.sum_card_components_type D]
    rw [hsumJ]
    simp only [Fintype.card_coe]
    ring
  calc
    ∑ x ∈ rt.newRootOldCollisionEvent D hDI l, w x
        ≤ ∑ p : rt.NewRootOldIndex (U := U) D,
            (∑ x ∈ (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
                (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2), w x) :=
            hunion
    _ ≤ ∑ p : rt.NewRootOldIndex (U := U) D,
          (κ / B.avgDegree) *
            rt.acceptedMass B hpos hE D hDI K h l
              (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2) := hsum
    _ = ((rt.Rset D).card : ℝ) * (((rt.I \ D).card : ℝ)) * (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hcard

lemma newRootOldCollisionEventExcl_acceptMass_le_tree (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (r1 r2 : ↥(rt.Rset D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootOldCollisionEventExcl D hDI r1 r2 l) ≤
      ((rt.Rset D).card : ℝ) * (((rt.I \ D).card : ℝ)) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  refine le_trans (rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
    (rt.newRootOldCollisionEventExcl_subset (D := D) (hDI := hDI) r1 r2 l)) ?_
  exact rt.newRootOldCollision_acceptMass_le_tree B hpos hE D hDI K h hsupp l x0 hx0 hNr hn

end LeafRootedTree

end LeafCondition
