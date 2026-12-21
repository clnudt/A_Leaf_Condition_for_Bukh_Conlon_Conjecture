import LeafCondition.ForestCount
import LeafCondition.ComponentChoice
import LeafCondition.BranchGeometry
import LeafCondition.ConnectedI
import Mathlib

/-!
# The quotient tree of the phase components

The quotient graph on the components of `T[I \ D]` and `T[D]`, and its degree
formula.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma exists_unique_component {E : Finset V} {b : V} (hb : b ∈ rt.I \ E) :
    ∃! J : ↥(rt.components E), b ∈ J.1 := by
  classical
  obtain ⟨J, hJ, hbJ⟩ := rt.exists_component_mem hb
  refine ⟨⟨J, hJ⟩, hbJ, ?_⟩
  intro J' hJ'
  apply Subtype.ext
  exact (rt.component_eq_of_mem_inter hJ J'.2 hbJ hJ').symm

lemma atMostOne_Bset_mem_component {D U C : Finset V} (hDI : D ⊆ rt.I)
    (hU : U ∈ rt.components D) (hC : C ∈ rt.components (rt.I \ D))
    {b1 b2 : V} (hb1 : b1 ∈ rt.Bset U) (hb2 : b2 ∈ rt.Bset U)
    (hb1C : b1 ∈ C) (hb2C : b2 ∈ C) :
    b1 = b2 := by
  classical
  have hUconn := rt.component_connected hU
  have hCconn := rt.component_connected hC
  have hCD : C ⊆ D := by
    have h := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  have hdisj : Disjoint U C := by
    rw [Finset.disjoint_left]
    intro x hxU hxC
    have hxID : x ∈ rt.I \ D := rt.component_subset_I_sdiff hU hxU
    exact (Finset.mem_sdiff.mp hxID).2 (hCD hxC)
  obtain ⟨u1, hu1, hu1b1⟩ := (rt.mem_Bset.mp hb1).2.2
  obtain ⟨u2, hu2, hu2b2⟩ := (rt.mem_Bset.mp hb2).2.2
  exact (atMostOneEdge_between_connected (H := rt.G) rt.isTree hUconn hCconn
    hdisj hu1 hu2 hb1C hb2C hu1b1 hu2b2).2

noncomputable abbrev QVertex (D : Finset V) : Type _ :=
  ↥(rt.components D) ⊕ ↥(rt.components (rt.I \ D))

def compAdj (D : Finset V) (U : ↥(rt.components D))
    (C : ↥(rt.components (rt.I \ D))) : Prop :=
  ∃ b ∈ rt.Bset U.1, b ∈ C.1

noncomputable def quotientGraph (D : Finset V) : SimpleGraph (rt.QVertex D) where
  Adj x y :=
    match x, y with
    | Sum.inl U, Sum.inr C => rt.compAdj D U C
    | Sum.inr C, Sum.inl U => rt.compAdj D U C
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl U =>
      cases y with
      | inl U' => exact h
      | inr C => exact h
    | inr C =>
      cases y with
      | inl U => exact h
      | inr C' => exact h
  ⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl U => exact h
    | inr C => exact h
  ⟩

lemma quotientGraph_isBipartiteWith (D : Finset V) :
    (rt.quotientGraph D).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  constructor
  · rw [Set.disjoint_left]
    rintro x ⟨U, rfl⟩ ⟨C, hC⟩
    exact Sum.inl_ne_inr hC.symm
  · intro x y h
    cases x with
    | inl U =>
      cases y with
      | inl U' => exact h.elim
      | inr C => exact Or.inl ⟨⟨U, rfl⟩, ⟨C, rfl⟩⟩
    | inr C =>
      cases y with
      | inl U => exact Or.inr ⟨⟨C, rfl⟩, ⟨U, rfl⟩⟩
      | inr C' => exact h.elim

lemma mem_I_sdiff_sdiff_of_mem_D {D : Finset V} (hDI : D ⊆ rt.I) {b : V}
    (hb : b ∈ D) : b ∈ rt.I \ (rt.I \ D) := by
  rw [rt.sdiff_sdiff_eq_of_subset hDI]
  exact hb

noncomputable def componentDofBset {D : Finset V} (hDI : D ⊆ rt.I)
    (U : ↥(rt.components D)) (b : V) (hb : b ∈ rt.Bset U.1) :
    ↥(rt.components (rt.I \ D)) :=
  Classical.choose (rt.exists_unique_component (E := rt.I \ D) (b := b)
    (rt.mem_I_sdiff_sdiff_of_mem_D hDI (rt.component_Bset_subset_D U.2 hb)))

lemma mem_componentDofBset {D : Finset V} (hDI : D ⊆ rt.I)
    (U : ↥(rt.components D)) {b : V} (hb : b ∈ rt.Bset U.1) :
    b ∈ (rt.componentDofBset hDI U b hb).1 := by
  classical
  dsimp [componentDofBset]
  exact (Classical.choose_spec (rt.exists_unique_component (E := rt.I \ D) (b := b)
    (rt.mem_I_sdiff_sdiff_of_mem_D hDI (rt.component_Bset_subset_D U.2 hb)))).1

lemma componentDofBset_eq {D : Finset V} (hDI : D ⊆ rt.I)
    (U : ↥(rt.components D)) {b : V} (hb : b ∈ rt.Bset U.1)
    {C : ↥(rt.components (rt.I \ D))} (hbC : b ∈ C.1) :
    rt.componentDofBset hDI U b hb = C := by
  classical
  apply Subtype.ext
  exact rt.component_eq_of_mem_inter (rt.componentDofBset hDI U b hb).2 C.2
    (rt.mem_componentDofBset hDI U hb) hbC

lemma degree_inl {D : Finset V} (hDI : D ⊆ rt.I) (U : ↥(rt.components D)) :
    (rt.quotientGraph D).degree (Sum.inl U) = (rt.Bset U.1).card := by
  classical
  have hcard : (rt.Bset U.1).card =
      (rt.quotientGraph D).degree (Sum.inl U) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun b hb => Sum.inr (rt.componentDofBset hDI U b hb)) ?_ ?_ ?_
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset]
      change rt.compAdj D U (rt.componentDofBset hDI U b hb)
      exact ⟨b, hb, rt.mem_componentDofBset hDI U hb⟩
    · intro b1 hb1 b2 hb2 h
      have hC : rt.componentDofBset hDI U b1 hb1 =
          rt.componentDofBset hDI U b2 hb2 := by
        injection h with hC
      have hb1C : b1 ∈ (rt.componentDofBset hDI U b1 hb1).1 :=
        rt.mem_componentDofBset hDI U hb1
      have hb2C : b2 ∈ (rt.componentDofBset hDI U b2 hb2).1 :=
        rt.mem_componentDofBset hDI U hb2
      have hb2C' : b2 ∈ (rt.componentDofBset hDI U b1 hb1).1 := by
        rw [← hC] at hb2C
        exact hb2C
      exact rt.atMostOne_Bset_mem_component hDI U.2
        (rt.componentDofBset hDI U b1 hb1).2 hb1 hb2 hb1C hb2C'
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      cases x with
      | inl U' => exact hx.elim
      | inr C =>
        change rt.compAdj D U C at hx
        rcases hx with ⟨b, hb, hbC⟩
        refine ⟨b, hb, ?_⟩
        rw [rt.componentDofBset_eq hDI U hb hbC]
  exact hcard.symm

noncomputable def componentIDofBset {D : Finset V}
    (C : ↥(rt.components (rt.I \ D))) (b : V) (hb : b ∈ rt.Bset C.1) :
    ↥(rt.components D) :=
  Classical.choose (rt.exists_unique_component (E := D) (b := b)
    ((rt.component_Bset_subset_D (D := rt.I \ D) C.2) hb))

lemma mem_componentIDofBset {D : Finset V}
    (C : ↥(rt.components (rt.I \ D))) {b : V} (hb : b ∈ rt.Bset C.1) :
    b ∈ (rt.componentIDofBset C b hb).1 := by
  classical
  dsimp [componentIDofBset]
  exact (Classical.choose_spec (rt.exists_unique_component (E := D) (b := b)
    ((rt.component_Bset_subset_D (D := rt.I \ D) C.2) hb))).1

lemma componentIDofBset_eq {D : Finset V}
    (C : ↥(rt.components (rt.I \ D))) {b : V} (hb : b ∈ rt.Bset C.1)
    {U : ↥(rt.components D)} (hbU : b ∈ U.1) :
    rt.componentIDofBset C b hb = U := by
  classical
  apply Subtype.ext
  exact rt.component_eq_of_mem_inter (rt.componentIDofBset C b hb).2 U.2
    (rt.mem_componentIDofBset C hb) hbU

lemma degree_inr {D : Finset V} (hDI : D ⊆ rt.I)
    (C : ↥(rt.components (rt.I \ D))) :
    (rt.quotientGraph D).degree (Sum.inr C) = (rt.Bset C.1).card := by
  classical
  have hCD : C.1 ⊆ D := by
    have h := rt.component_subset_I_sdiff C.2
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  have hcard : (rt.Bset C.1).card =
      (rt.quotientGraph D).degree (Sum.inr C) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun b hb => Sum.inl (rt.componentIDofBset C b hb)) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbI, hbnotC, c, hcC, hcb⟩ := rt.mem_Bset.mp hb
      rw [SimpleGraph.mem_neighborFinset]
      change rt.compAdj D (rt.componentIDofBset C b hb) C
      have hbU : b ∈ (rt.componentIDofBset C b hb).1 :=
        rt.mem_componentIDofBset C hb
      have hcD : c ∈ D := hCD hcC
      have hcnotU : c ∉ (rt.componentIDofBset C b hb).1 := by
        intro hcU
        have hcID := rt.component_subset_I_sdiff
          (rt.componentIDofBset C b hb).2 hcU
        exact (Finset.mem_sdiff.mp hcID).2 hcD
      have hcBsetU : c ∈ rt.Bset (rt.componentIDofBset C b hb).1 := by
        refine rt.mem_Bset.mpr ⟨?_, hcnotU, ?_⟩
        · exact hDI hcD
        · exact ⟨b, hbU, hcb.symm⟩
      exact ⟨c, hcBsetU, hcC⟩
    · intro b1 hb1 b2 hb2 h
      have hU : rt.componentIDofBset C b1 hb1 =
          rt.componentIDofBset C b2 hb2 := by
        injection h with hU
      have hb1U : b1 ∈ (rt.componentIDofBset C b1 hb1).1 :=
        rt.mem_componentIDofBset C hb1
      have hb2U : b2 ∈ (rt.componentIDofBset C b2 hb2).1 :=
        rt.mem_componentIDofBset C hb2
      have hb2U' : b2 ∈ (rt.componentIDofBset C b1 hb1).1 := by
        rw [← hU] at hb2U
        exact hb2U
      obtain ⟨_, _, c1, hc1C, hc1b1⟩ := rt.mem_Bset.mp hb1
      obtain ⟨_, _, c2, hc2C, hc2b2⟩ := rt.mem_Bset.mp hb2
      have hUconn := rt.component_connected (rt.componentIDofBset C b1 hb1).2
      have hCconn := rt.component_connected C.2
      have hdisj : Disjoint (rt.componentIDofBset C b1 hb1).1 C.1 := by
        rw [Finset.disjoint_left]
        intro x hxU hxC
        have hxID := rt.component_subset_I_sdiff
          (rt.componentIDofBset C b1 hb1).2 hxU
        exact (Finset.mem_sdiff.mp hxID).2 (hCD hxC)
      exact (atMostOneEdge_between_connected (H := rt.G) rt.isTree hUconn hCconn
        hdisj hb1U hb2U' hc1C hc2C hc1b1.symm hc2b2.symm).1
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      cases x with
      | inr C' => exact hx.elim
      | inl U =>
        change rt.compAdj D U C at hx
        rcases hx with ⟨c, hcBsetU, hcC⟩
        obtain ⟨hcI, hcnotU, u, huU, huc⟩ := rt.mem_Bset.mp hcBsetU
        have huI : u ∈ rt.I :=
          (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff U.2 huU)).1
        have huDnot : u ∉ D :=
          (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff U.2 huU)).2
        have huCnot : u ∉ C.1 := by
          intro huC
          exact huDnot (hCD huC)
        have huBsetC : u ∈ rt.Bset C.1 := by
          refine rt.mem_Bset.mpr ⟨huI, huCnot, ?_⟩
          exact ⟨c, hcC, huc.symm⟩
        refine ⟨u, huBsetC, ?_⟩
        rw [rt.componentIDofBset_eq C huBsetC huU]
  exact hcard.symm

lemma sum_Bset_components_le_cross {E : Finset V} (hEI : E ⊆ rt.I) :
    (∑ J : ↥(rt.components E), (rt.Bset J.1).card) ≤
      ((rt.edgeFinsetIn rt.I) \
        (rt.edgeFinsetIn E ∪ rt.edgeFinsetIn (rt.I \ E))).card := by
  classical
  let cross : Finset (Sym2 V) :=
    (rt.edgeFinsetIn rt.I) \
      (rt.edgeFinsetIn E ∪ rt.edgeFinsetIn (rt.I \ E))
  change (∑ J : ↥(rt.components E), (rt.Bset J.1).card) ≤ cross.card
  let Dom := Σ J : ↥(rt.components E), ↥(rt.Bset J.1)
  have hsel : ∀ (J : ↥(rt.components E)) (b : ↥(rt.Bset J.1)),
      ∃ v : V, v ∈ J.1 ∧ rt.G.Adj v b.1 := by
    intro J b
    obtain ⟨_, _, v, hvJ, hvb⟩ := rt.mem_Bset.mp b.2
    exact ⟨v, hvJ, hvb⟩
  let selV : (J : ↥(rt.components E)) → (b : ↥(rt.Bset J.1)) → V :=
    fun J b => Classical.choose (hsel J b)
  have selV_spec : ∀ (J : ↥(rt.components E)) (b : ↥(rt.Bset J.1)),
      selV J b ∈ J.1 ∧ rt.G.Adj (selV J b) b.1 :=
    fun J b => Classical.choose_spec (hsel J b)
  have edge_mem_cross : ∀ (J : ↥(rt.components E)) (b : ↥(rt.Bset J.1)),
      s(selV J b, b.1) ∈ cross := by
    intro J b
    have hvJ : selV J b ∈ J.1 := (selV_spec J b).1
    have hvb : rt.G.Adj (selV J b) b.1 := (selV_spec J b).2
    have hvI : selV J b ∈ rt.I :=
      (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff J.2 hvJ)).1
    have hvnotE : selV J b ∉ E :=
      (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff J.2 hvJ)).2
    have hbI : b.1 ∈ rt.I := (rt.mem_Bset.mp b.2).1
    have hbE : b.1 ∈ E := rt.component_Bset_subset_D J.2 b.2
    have heEdge : s(selV J b, b.1) ∈ rt.G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := rt.G)).mpr hvb)
    have heInI : s(selV J b, b.1) ∈ rt.edgeFinsetIn rt.I := by
      rw [rt.mem_edgeFinsetIn]
      refine ⟨heEdge, ?_⟩
      intro x hx
      rw [Sym2.mem_toFinset] at hx
      rcases Sym2.mem_iff.mp hx with hxv | hxb
      · rw [hxv]
        exact hvI
      · rw [hxb]
        exact hbI
    have heNotE : s(selV J b, b.1) ∉ rt.edgeFinsetIn E := by
      intro he
      rw [rt.mem_edgeFinsetIn] at he
      apply hvnotE
      apply he.2
      rw [Sym2.mem_toFinset]
      exact Sym2.mem_iff.mpr (Or.inl rfl)
    have heNotIE : s(selV J b, b.1) ∉ rt.edgeFinsetIn (rt.I \ E) := by
      intro he
      rw [rt.mem_edgeFinsetIn] at he
      have hbNotIE : b.1 ∉ rt.I \ E := by
        intro h
        exact (Finset.mem_sdiff.mp h).2 hbE
      exact hbNotIE (he.2 (by
        rw [Sym2.mem_toFinset]
        exact Sym2.mem_iff.mpr (Or.inr rfl)))
    have heNotUnion : s(selV J b, b.1) ∉
        (rt.edgeFinsetIn E ∪ rt.edgeFinsetIn (rt.I \ E)) := by
      rw [Finset.mem_union]
      push_neg
      exact ⟨heNotE, heNotIE⟩
    exact Finset.mem_sdiff.mpr ⟨heInI, heNotUnion⟩
  let f : Dom → ↥cross := fun x =>
    let J := x.1
    let b := x.2
    ⟨s(selV J b, b.1), edge_mem_cross J b⟩
  have hf_inj : Function.Injective f := by
    intro x1 x2 h
    rcases x1 with ⟨J1, b1⟩
    rcases x2 with ⟨J2, b2⟩
    have hEdge : s(selV J1 b1, b1.1) = s(selV J2 b2, b2.1) :=
      congrArg Subtype.val h
    have hv1J1 : selV J1 b1 ∈ J1.1 := (selV_spec J1 b1).1
    have hv2J2 : selV J2 b2 ∈ J2.1 := (selV_spec J2 b2).1
    have hv1notE : selV J1 b1 ∉ E :=
      (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff J1.2 hv1J1)).2
    have hb2E : b2.1 ∈ E := rt.component_Bset_subset_D J2.2 b2.2
    rcases Sym2.eq_iff.mp hEdge with ⟨hv, hb⟩ | ⟨hvE, _hbE⟩
    · have hv1J2 : selV J1 b1 ∈ J2.1 := by
        rw [hv]
        exact hv2J2
      have hJ : J1 = J2 := by
        apply Subtype.ext
        exact rt.component_eq_of_mem_inter J1.2 J2.2 hv1J1 hv1J2
      cases hJ
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subtype.ext hb)
    · have hv1E : selV J1 b1 ∈ E := by
        rw [hvE]
        exact hb2E
      exact (hv1notE hv1E).elim
  have hcard_le : Fintype.card Dom ≤ Fintype.card ↥cross :=
    Fintype.card_le_of_injective f hf_inj
  simpa [Dom, Fintype.card_coe] using hcard_le

lemma card_mul_two_le_sum_Bset {E : Finset V}
    (h : ∀ J ∈ rt.components E, 2 ≤ (rt.Bset J).card) :
    2 * (rt.components E).card ≤
      ∑ J : ↥(rt.components E), (rt.Bset J.1).card := by
  classical
  calc
    2 * (rt.components E).card = ∑ J : ↥(rt.components E), (2 : ℕ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      ring
    _ ≤ ∑ J : ↥(rt.components E), (rt.Bset J.1).card := by
      refine Finset.sum_le_sum fun J _ => ?_
      exact h J.1 J.2

lemma component_Bset_nonempty {D C : Finset V} (hDI : D ⊆ rt.I)
    (hC : C ∈ rt.components (rt.I \ D)) (hDne : D ≠ rt.I) :
    (rt.Bset C).Nonempty := by
  classical
  have hCD : C ⊆ D := by
    have h := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  have hvID : ∃ v, v ∈ rt.I \ D := by
    by_contra h
    push_neg at h
    have hI_sub_D : rt.I ⊆ D := by
      intro x hx
      by_contra hxD
      exact h x (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
    have hIeqD : rt.I = D := Finset.Subset.antisymm hI_sub_D hDI
    exact hDne hIeqD.symm
  obtain ⟨v, hvID⟩ := hvID
  obtain ⟨c, hcC⟩ := rt.component_nonempty hC
  have hcI : c ∈ rt.I :=
    (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hC hcC)).1
  have hvnotC : v ∉ C := by
    intro hvC
    exact (Finset.mem_sdiff.mp hvID).2 (hCD hvC)
  obtain ⟨p, hp⟩ := rt.isTree.connected.exists_isPath c v
  have hpI := rt.support_subset_I hcI (Finset.mem_sdiff.mp hvID).1 hp
  obtain ⟨a, haC, b, hbC, hab, hap, hbp⟩ :=
    Walk.exists_adj_of_mem_not_mem p hcC hvnotC
  have hbI : b ∈ rt.I := hpI b hbp
  exact ⟨b, rt.mem_Bset.mpr ⟨hbI, hbC, a, haC, hab⟩⟩

lemma component_choice {D : Finset V} (hDI : D ⊆ rt.I)
    (hD : D.Nonempty) (hDne : D ≠ rt.I)
    (hbound : ∀ U ∈ rt.components D, 2 ≤ (rt.Bset U).card) :
    ∃ C ∈ rt.components (rt.I \ D), (rt.Bset C).card = 1 := by
  classical
  let cross : Finset (Sym2 V) :=
    (rt.edgeFinsetIn rt.I) \
      (rt.edgeFinsetIn D ∪ rt.edgeFinsetIn (rt.I \ D))
  let cross' : Finset (Sym2 V) :=
    (rt.edgeFinsetIn rt.I) \
      (rt.edgeFinsetIn (rt.I \ D) ∪ rt.edgeFinsetIn D)
  have hcross_eq : cross = cross' := by
    dsimp [cross, cross']
    rw [Finset.union_comm]
  by_contra hno
  push_neg at hno
  have hbound' : ∀ C ∈ rt.components (rt.I \ D), 2 ≤ (rt.Bset C).card := by
    intro C hC
    have hpos : 0 < (rt.Bset C).card :=
      Finset.card_pos.mpr (rt.component_Bset_nonempty hDI hC hDne)
    have hne1 : (rt.Bset C).card ≠ 1 := hno C hC
    omega
  have hsumD_ge := rt.card_mul_two_le_sum_Bset (E := D) hbound
  have hsumD_le : (∑ U : ↥(rt.components D), (rt.Bset U.1).card) ≤ cross.card :=
    rt.sum_Bset_components_le_cross hDI
  have hE_ge_t : 2 * (rt.components D).card ≤ cross.card :=
    le_trans hsumD_ge hsumD_le
  have hsumID_ge := rt.card_mul_two_le_sum_Bset (E := rt.I \ D) hbound'
  have hsumID_le : (∑ C : ↥(rt.components (rt.I \ D)), (rt.Bset C.1).card) ≤ cross.card := by
    have h := rt.sum_Bset_components_le_cross (E := rt.I \ D) (hEI := Finset.sdiff_subset)
    rw [rt.sdiff_sdiff_eq_of_subset hDI] at h
    have h' : (∑ C : ↥(rt.components (rt.I \ D)), (rt.Bset C.1).card) ≤ cross'.card := by
      simpa [cross'] using h
    rw [← hcross_eq] at h'
    exact h'
  have hE_ge_s : 2 * (rt.components (rt.I \ D)).card ≤ cross.card :=
    le_trans hsumID_ge hsumID_le
  have hcross_card := rt.cross_card_add_one hDI
  change cross.card + 1 = (rt.components D).card +
    (rt.components (rt.I \ D)).card at hcross_card
  omega

end LeafRootedTree

end LeafCondition
