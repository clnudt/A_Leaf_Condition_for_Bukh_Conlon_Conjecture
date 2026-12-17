import LeafCondition.TreeSplit
import LeafCondition.PhaseResampling
import LeafCondition.PhaseConditional
import LeafCondition.OneBoundaryUpper
import LeafCondition.ComponentChoice
import LeafCondition.BranchGeometry
import LeafCondition.RectangleAlgebra
import LeafCondition.PhaseExtendedOldMarginal

/-! # Tree split and reference-kernel mass bounds

The component-recovery proof uses two ingredients that are independent of the
acceptance weights:

* the pointwise tree-homomorphism split at a vertex, and
* the fact that the reference kernel
  \[
    Q_0(z,a_1,a_2\mid f)=\mathrm{condZ\_W}(z\mid f)\,
      \pi(a_1\mid f,z)\,\pi(a_2\mid f,z)
  \]
  has total mass at most one.

This file records those two inputs in the form needed for the reference
measure of `lem:outside` and `lem:component-recovery`.
-/

namespace LeafCondition

namespace LeafRootedTree

open Finset
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (rt : LeafRootedTree V)

set_option maxHeartbeats 4000000 in
lemma innerLaw_mass_split_at_vertex
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (v : ↥rt.I) (A : Finset ↥rt.I) (hvA : v ∉ A)
    (hH1 : ((innerGraph rt).induce (insert v A : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert v A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (f : ↥rt.I → U) (a : U) (hfv : f v = a) :
    (rt.innerLaw B hpos hE).mass f =
      (treeHomLaw ((innerGraph rt).induce (insert v A : Set ↥rt.I)) hH1
        (fun x : ↥(insert v A : Set ↥rt.I) => rt.colour x.1)
        (by intro x y hxy; exact rt.colour_proper (show (innerGraph rt).Adj x.1 y.1 from hxy))
        B hpos hE).mass (fun x : ↥(insert v A : Set ↥rt.I) => f x.1) *
      (treeHomLaw ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)) hH2
        (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => rt.colour x.1)
        (by intro x y hxy; exact rt.colour_proper (show (innerGraph rt).Adj x.1 y.1 from hxy))
        B hpos hE).mass (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => f x.1) /
      ((LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ)) := by
  classical
  have h := treeHomLaw_split (innerGraph rt) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro x y hxy; exact rt.colour_proper hxy)
    B hpos hE v A hvA hH1 hH2 hnoCross f a hfv
  simpa [innerLaw] using h

set_option maxHeartbeats 4000000 in
lemma no_cross_of_interface_data
    (uI yI : ↥rt.I) (A : Finset ↥rt.I)
    (huA : uI ∉ A) (hyA : yI ∈ A)
    (huy : (innerGraph rt).Adj uI yI)
    (hAconn : ((innerGraph rt).induce (A : Set ↥rt.I)).Connected)
    (hnoCrossA : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) :
    ∀ a ∈ A \ {yI},
      ∀ b ∈ Finset.univ \ (insert yI (A \ {yI}) : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b := by
  classical
  intro a ha b hb hab
  have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
  have hay : a ≠ yI := by
    have h := (Finset.mem_sdiff.mp ha).2
    simpa using h
  have hinsert : insert yI (A \ {yI}) = A := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hxA, -⟩)
      · exact hyA
      · exact hxA
    · intro hx
      by_cases hxy : x = yI
      · left
        exact hxy
      · right
        exact ⟨hx, hxy⟩
  have hbnotA : b ∉ A := by
    intro hbA
    have hb' := (Finset.mem_sdiff.mp hb).2
    exact hb' (by rw [hinsert]; exact hbA)
  by_cases hbu : b = uI
  · subst hbu
    have hBconn : ((innerGraph rt).induce (({b} : Finset ↥rt.I) : Set ↥rt.I)).Connected :=
      by
        haveI : Nonempty ↥(({b} : Finset ↥rt.I) : Set ↥rt.I) := ⟨⟨b, by simp⟩⟩
        haveI : Subsingleton ↥(({b} : Finset ↥rt.I) : Set ↥rt.I) :=
          ⟨fun x y => Subtype.ext (by
            have hx : x.1 = b := by simpa using x.2
            have hy : y.1 = b := by simpa using y.2
            exact hx.trans hy.symm)⟩
        exact SimpleGraph.Connected.of_subsingleton
    have hdisj : Disjoint A ({b} : Finset ↥rt.I) := by
      rw [Finset.disjoint_singleton_right]
      exact hbnotA
    have hone := atMostOneEdge_between_connected (H := innerGraph rt)
      rt.isTree_induce_I hAconn hBconn hdisj hyA haA
      (Finset.mem_singleton_self b) (Finset.mem_singleton_self b)
      huy.symm hab
    exact hay hone.1.symm
  · have hb' : b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I) := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ b, ?_⟩
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hbu h
      · exact hbnotA h
    exact hnoCrossA a haA b hb' hab

set_option maxHeartbeats 4000000 in
lemma interface_tree_split_at_y
    (uI yI : ↥rt.I) (A : Finset ↥rt.I)
    (huA : uI ∉ A) (hyA : yI ∈ A)
    (huy : (innerGraph rt).Adj uI yI)
    (hAconn : ((innerGraph rt).induce (A : Set ↥rt.I)).Connected)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCrossA : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) :
    ((innerGraph rt).induce (insert yI (A \ {yI}) : Set ↥rt.I)).IsTree ∧
      ((innerGraph rt).induce
          (↑(Finset.univ \ (A \ {yI})) : Set ↥rt.I)).IsTree ∧
      (∀ a ∈ A \ {yI},
        ∀ b ∈ Finset.univ \ (insert yI (A \ {yI}) : Finset ↥rt.I),
          ¬ (innerGraph rt).Adj a b) := by
  classical
  have hinsert : insert yI (A \ {yI}) = A := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hxA, -⟩)
      · exact hyA
      · exact hxA
    · intro hx
      by_cases hxy : x = yI
      · left
        exact hxy
      · right
        exact ⟨hx, hxy⟩
  have hH1' : ((innerGraph rt).induce (insert yI (A \ {yI}) : Set ↥rt.I)).IsTree := by
    have hinsertSet : (insert yI ((A : Set ↥rt.I) \ {yI})) = (A : Set ↥rt.I) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hxA, -⟩)
        · exact hyA
        · exact hxA
      · intro hx
        by_cases hxy : x = yI
        · left
          exact hxy
        · right
          exact ⟨hx, hxy⟩
    rw [hinsertSet]
    exact ⟨hAconn, rt.isTree_induce_I.isAcyclic.induce _⟩
  have hset2 : Finset.univ \ (A \ {yI}) = insert yI (Finset.univ \ A) := by
    ext x
    by_cases hxy : x = yI <;> simp [hxy]
  have hy_not : yI ∉ (Finset.univ \ A : Finset ↥rt.I) := by
    simp [hyA]
  have hu_in : uI ∈ (Finset.univ \ A : Finset ↥rt.I) := by
    simp [huA]
  have hcomp0 := connected_induce_insert (H := innerGraph rt) (A := Finset.univ \ A)
    (v := yI) (y := uI) hH2.connected hy_not hu_in huy.symm
  have hH2' : ((innerGraph rt).induce
      (↑(Finset.univ \ (A \ {yI})) : Set ↥rt.I)).IsTree := by
    rw [hset2]
    have hsetCoe : (↑(insert yI (Finset.univ \ A)) : Set ↥rt.I) =
        insert yI ((Finset.univ \ A : Finset ↥rt.I) : Set ↥rt.I) := by
      simp
    rw [hsetCoe]
    exact ⟨hcomp0, rt.isTree_induce_I.isAcyclic.induce _⟩
  have hn := rt.no_cross_of_interface_data uI yI A huA hyA huy hAconn hnoCrossA
  exact ⟨hH1', hH2', hn⟩

noncomputable def combineAt (v : ↥rt.I) (A : Finset ↥rt.I)
    (x1 : ↥(insert v A : Set ↥rt.I) → U)
    (x2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U) :
    ↥rt.I → U :=
  fun w =>
    if hw : w ∈ (insert v A : Set ↥rt.I) then
      x1 ⟨w, hw⟩
    else
      x2 ⟨w, by
        have hwA : w ∉ A := by
          intro hwA
          exact hw (Set.mem_insert_of_mem v (Finset.mem_coe.mpr hwA))
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩)⟩

lemma mem_Rset_iff_rootParent_mem (S : Finset V) (r : ↥rt.R) :
    r.1 ∈ rt.Rset S ↔ (rt.rootParent r).1 ∈ S := by
  constructor
  · exact rt.rootParent_mem_of_mem_Rset (r := r)
  · intro hp
    exact rt.mem_Rset.mpr ⟨r.2, rt.rootParent r, hp, (rt.rootParent_adj r).symm⟩

noncomputable def combineWAtPending (C : Finset V)
    (w1 : ↥(rt.Rset C) → U)
    (w2 : ↥(rt.Rset (rt.I \ C)) → U) :
    ↥rt.R → U :=
  fun r =>
    if h : r.1 ∈ rt.Rset C then
      w1 ⟨r.1, h⟩
    else
      w2 ⟨r.1, by
        have hparentNotC : (rt.rootParent r).1 ∉ C := by
          intro hp
          exact h ((rt.mem_Rset_iff_rootParent_mem C r).mpr hp)
        exact (rt.mem_Rset_iff_rootParent_mem (rt.I \ C) r).mpr
          (Finset.mem_sdiff.mpr ⟨(rt.rootParent r).2, hparentNotC⟩)⟩

lemma combineWAtPending_agree_on_Rset (C : Finset V)
    (w1 w1' : ↥(rt.Rset C) → U)
    (w2 w2' : ↥(rt.Rset (rt.I \ C)) → U)
    (h1 : ∀ r : ↥(rt.Rset C), w1 r = w1' r) :
    ∀ r : ↥rt.R, r.1 ∈ rt.Rset C →
      rt.combineWAtPending C w1 w2 r = rt.combineWAtPending C w1' w2' r := by
  intro r hr
  dsimp only [combineWAtPending]
  rw [dif_pos hr, dif_pos hr]
  exact h1 ⟨r.1, hr⟩

lemma combineWAtPending_agree_outside (C : Finset V)
    (w1 w1' : ↥(rt.Rset C) → U)
    (w2 w2' : ↥(rt.Rset (rt.I \ C)) → U)
    (h2 : ∀ r : ↥(rt.Rset (rt.I \ C)), w2 r = w2' r) :
    ∀ r : ↥rt.R, r.1 ∈ rt.Rset (rt.I \ C) →
      rt.combineWAtPending C w1 w2 r = rt.combineWAtPending C w1' w2' r := by
  intro r hrIC
  have hrNotC : r.1 ∉ rt.Rset C := by
    intro hrC
    have hpC := (rt.mem_Rset_iff_rootParent_mem C r).mp hrC
    have hpIC := (rt.mem_Rset_iff_rootParent_mem (rt.I \ C) r).mp hrIC
    exact (Finset.mem_sdiff.mp hpIC).2 hpC
  dsimp only [combineWAtPending]
  rw [dif_neg hrNotC, dif_neg hrNotC]
  exact h2 ⟨r.1, hrIC⟩

lemma combineWAtPending_mem_Rset (C : Finset V)
    (w1 : ↥(rt.Rset C) → U) (w2 : ↥(rt.Rset (rt.I \ C)) → U)
    {r : ↥rt.R} (hr : r.1 ∈ rt.Rset C) :
    rt.combineWAtPending C w1 w2 r = w1 ⟨r.1, hr⟩ := by
  dsimp only [combineWAtPending]
  rw [dif_pos hr]

lemma combineAt_agree_on_C (v : ↥rt.I) (A : Finset ↥rt.I) (C : Finset V)
    (hC : ∀ x : ↥rt.I, x ∈ (insert v A : Set ↥rt.I) ↔ x.1 ∈ C)
    (x1 x1' : ↥(insert v A : Set ↥rt.I) → U)
    (x2 x2' : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U)
    (h1 : ∀ s : ↥(insert v A : Set ↥rt.I), x1 s = x1' s) :
    ∀ w : ↥rt.I, w.1 ∈ C →
      rt.combineAt v A x1 x2 w = rt.combineAt v A x1' x2' w := by
  intro w hwC
  have hwS1 : w ∈ (insert v A : Set ↥rt.I) := (hC w).mpr hwC
  dsimp only [combineAt]
  rw [dif_pos hwS1, dif_pos hwS1]
  exact h1 ⟨w, hwS1⟩

lemma combineAt_agree_outside (v : ↥rt.I) (A : Finset ↥rt.I) (C : Finset V)
    (hC : ∀ x : ↥rt.I, x ∈ (insert v A : Set ↥rt.I) ↔ x.1 ∈ C)
    (x1 x1' : ↥(insert v A : Set ↥rt.I) → U)
    (x2 x2' : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U)
    (h2 : ∀ s : ↥(↑(Finset.univ \ A) : Set ↥rt.I), x2 s = x2' s) :
    ∀ w : ↥rt.I, w.1 ∈ rt.I \ C →
      rt.combineAt v A x1 x2 w = rt.combineAt v A x1' x2' w := by
  intro w hwIC
  have hwNotC : w.1 ∉ C := (Finset.mem_sdiff.mp hwIC).2
  have hwNotS1 : ¬ w ∈ (insert v A : Set ↥rt.I) := by
    intro hwS1
    exact hwNotC ((hC w).mp hwS1)
  have hwS2 : w ∈ (↑(Finset.univ \ A) : Set ↥rt.I) := by
    rw [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ w, ?_⟩
    intro hwA
    exact hwNotS1 (Set.mem_insert_of_mem v (Finset.mem_coe.mpr hwA))
  dsimp only [combineAt]
  rw [dif_neg hwNotS1, dif_neg hwNotS1]
  exact h2 ⟨w, hwS2⟩

lemma combineAt_restrict_left (v : ↥rt.I) (A : Finset ↥rt.I)
    (y1 : ↥(insert v A : Set ↥rt.I) → U)
    (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U) :
    (fun x : ↥(insert v A : Set ↥rt.I) => rt.combineAt v A y1 y2 x.1) = y1 := by
  funext x
  dsimp only [combineAt]
  rw [dif_pos x.2]

lemma combineAt_restrict_right (v : ↥rt.I) (A : Finset ↥rt.I) (hvA : v ∉ A)
    (y1 : ↥(insert v A : Set ↥rt.I) → U)
    (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U)
    (a : U) (hy1 : y1 ⟨v, by simp⟩ = a) (hy2 : y2 ⟨v, by simp [hvA]⟩ = a) :
    (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) =>
      rt.combineAt v A y1 y2 x.1) = y2 := by
  funext x
  have hxA : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
  by_cases hxv : x.1 = v
  · subst hxv
    dsimp only [combineAt]
    rw [dif_pos (by simp)]
    exact hy1.trans hy2.symm
  · dsimp only [combineAt]
    rw [dif_neg (by
      intro hmem
      rcases (Set.mem_insert_iff.mp hmem) with h | h
      · exact hxv h
      · exact hxA (Finset.mem_coe.mp h))]

lemma combineAt_restrict (v : ↥rt.I) (A : Finset ↥rt.I)
    (x : ↥rt.I → U) :
    rt.combineAt v A
        (fun s : ↥(insert v A : Set ↥rt.I) => x s.1)
        (fun s : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => x s.1) = x := by
  funext w
  by_cases hw : w ∈ (insert v A : Set ↥rt.I)
  · dsimp only [combineAt]
    rw [dif_pos hw]
  · have hwNotA : w ∉ A := by
      intro hwA
      exact hw (Set.mem_insert_of_mem v (Finset.mem_coe.mpr hwA))
    have hwS2 : w ∈ (↑(Finset.univ \ A) : Set ↥rt.I) := by
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ w, hwNotA⟩
    dsimp only [combineAt]
    rw [dif_neg hw]

lemma combineWAtPending_eq_combineW (C : Finset V)
    (w1 : ↥(rt.Rset C) → U) (w2 : ↥(rt.Rset (rt.I \ C)) → U) :
    rt.combineWAtPending C w1 w2 = rt.combineW C w1 w2 := by
  funext r
  by_cases h : r.1 ∈ rt.Rset C
  · dsimp only [combineWAtPending]
    rw [dif_pos h]
    dsimp only [combineW]
    rw [dif_pos h]
  · dsimp only [combineWAtPending]
    rw [dif_neg h]
    dsimp only [combineW]
    rw [dif_neg h]

lemma restrictRset_combineWAtPending_C (C : Finset V)
    (w1 : ↥(rt.Rset C) → U) (w2 : ↥(rt.Rset (rt.I \ C)) → U) :
    rt.restrictRset C (rt.combineWAtPending C w1 w2) = w1 := by
  rw [combineWAtPending_eq_combineW]
  exact rt.restrictRset_D_combineW C w1 w2

lemma restrictRset_combineWAtPending_outside (C : Finset V)
    (w1 : ↥(rt.Rset C) → U) (w2 : ↥(rt.Rset (rt.I \ C)) → U) :
    rt.restrictRset (rt.I \ C) (rt.combineWAtPending C w1 w2) = w2 := by
  rw [combineWAtPending_eq_combineW]
  exact rt.restrictRset_ID_combineW C w1 w2

lemma combineWAtPending_restrictRset (C : Finset V) (w : ↥rt.R → U) :
    rt.combineWAtPending C (rt.restrictRset C w)
      (rt.restrictRset (rt.I \ C) w) = w := by
  rw [combineWAtPending_eq_combineW]
  exact rt.combineW_restrictRset C w

abbrev Side1 (v : ↥rt.I) (A : Finset ↥rt.I) (C : Finset V) (a : U) :=
  {x : ↥(insert v A : Set ↥rt.I) → U // x ⟨v, by simp⟩ = a} ×
    (↥(rt.Rset C) → U)

abbrev Side2 (v : ↥rt.I) (A : Finset ↥rt.I) (C : Finset V) (a : U) (hvA : v ∉ A) :=
  {x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U //
      x ⟨v, by simp [hvA]⟩ = a} ×
    (↥(rt.Rset (rt.I \ C)) → U)

set_option maxHeartbeats 6000000 in
noncomputable def sideEquiv (v : ↥rt.I) (A : Finset ↥rt.I) (C : Finset V)
    (a : U) (hvA : v ∉ A) :
    {ω : rt.Sample U // ω.1 v = a} ≃
      rt.Side1 v A C a × rt.Side2 v A C a hvA :=
  { toFun := fun ω =>
      let x1 : ↥(insert v A : Set ↥rt.I) → U :=
        fun s => ω.1.1 s.1
      let x2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U :=
        fun s => ω.1.1 s.1
      ( (⟨x1, by simpa using ω.2⟩, rt.restrictRset C ω.1.2),
        (⟨x2, by simpa using ω.2⟩, rt.restrictRset (rt.I \ C) ω.1.2) )
    invFun := fun p =>
      ⟨(rt.combineAt v A p.1.1.1 p.2.1.1,
        rt.combineWAtPending C p.1.2 p.2.2), by
        have h : rt.combineAt v A p.1.1.1 p.2.1.1 v =
            p.1.1.1 ⟨v, by simp⟩ := by
          dsimp only [combineAt]
          rw [dif_pos (by simp)]
        exact h.trans p.1.1.2⟩
    left_inv := by
      intro ω
      apply Subtype.ext
      apply Prod.ext
      · exact rt.combineAt_restrict v A ω.1.1
      · exact rt.combineWAtPending_restrictRset C ω.1.2
    right_inv := by
      intro p
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          exact rt.combineAt_restrict_left v A p.1.1.1 p.2.1.1
        · exact rt.restrictRset_combineWAtPending_C C p.1.2 p.2.2
      · apply Prod.ext
        · apply Subtype.ext
          exact rt.combineAt_restrict_right v A hvA p.1.1.1 p.2.1.1 a
            p.1.1.2 p.2.1.2
        · exact rt.restrictRset_combineWAtPending_outside C p.1.2 p.2.2 }

def blockAtPending (D C : Finset V) : rt.BlockIndex D → Prop
  | Sum.inl _ => False
  | Sum.inr r => r.1 ∈ rt.Rset C

noncomputable instance blockAtPendingDecidable (D C : Finset V) :
    DecidablePred (rt.blockAtPending D C) :=
  fun _ => Classical.propDecidable _

set_option maxHeartbeats 4000000 in
lemma blockDist_inr_mass_at_blockEquiv
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r : ↥(rt.Rset D)) (w : ↥rt.R → U) :
    (rt.blockDist B hpos D K x (Sum.inr r)).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w (Sum.inr r)) =
      (hostStep B hpos
          (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).mass
        (w ⟨r.1, rt.Rset_subset_R D r.2⟩) := by
  classical
  rw [rt.blockDist_inr_mass_eq B hpos D K x r
    ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)) w (Sum.inr r))]
  congr 1

set_option maxHeartbeats 4000000 in
lemma blockDist_inl_mass_at_blockEquiv
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (J : ↥(rt.components D)) (w : ↥rt.R → U) :
    (rt.blockDist B hpos D K x (Sum.inl J)).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w (Sum.inl J)) =
      (K J.1 (fun v : ↥J.1 =>
          x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).mass
        (rt.restrictW w J.1) := by
  classical
  rw [rt.blockEquiv_inl_eq_rootBlockFunEquiv_restrictW D J.2 w]
  exact rt.blockDist_inl_mass B hpos D K J.2 x (rt.restrictW w J.1)

set_option maxHeartbeats 6000000 in
lemma rootProduct_atC_congr
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D C : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x x' : ↥rt.I → U) (w w' : ↥rt.R → U)
    (hx : ∀ v : ↥rt.I, v.1 ∈ C → x v = x' v)
    (hw : ∀ r : ↥rt.R, r.1 ∈ rt.Rset C → w r = w' r) :
    (∏ b ∈ Finset.univ.filter (rt.blockAtPending D C),
        (rt.blockDist B hpos D K x b).mass
          ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w b)) =
      (∏ b ∈ Finset.univ.filter (rt.blockAtPending D C),
        (rt.blockDist B hpos D K x' b).mass
          ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w' b)) := by
  classical
  apply Finset.prod_congr rfl
  intro b hb
  have hbP := (Finset.mem_filter.mp hb).2
  cases b with
  | inl J => exact hbP.elim
  | inr r =>
      have hrC : r.1 ∈ rt.Rset C := hbP
      have hparentC : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ C :=
        rt.rootParent_mem_of_mem_Rset (r := ⟨r.1, rt.Rset_subset_R D r.2⟩) hrC
      rw [rt.blockDist_inr_mass_at_blockEquiv B hpos D K x r w,
        rt.blockDist_inr_mass_at_blockEquiv B hpos D K x' r w']
      rw [hx _ hparentC, hw ⟨r.1, rt.Rset_subset_R D r.2⟩ hrC]

set_option maxHeartbeats 6000000 in
lemma rootProduct_outside_congr
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D C : Finset V) (hDI : D ⊆ rt.I) (hCD : C ⊆ D)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x x' : ↥rt.I → U) (w w' : ↥rt.R → U)
    (hx : ∀ v : ↥rt.I, v.1 ∈ rt.I \ C → x v = x' v)
    (hw : ∀ r : ↥rt.R, r.1 ∈ rt.Rset (rt.I \ C) → w r = w' r) :
    (∏ b ∈ Finset.univ.filter (fun b => ¬ rt.blockAtPending D C b),
        (rt.blockDist B hpos D K x b).mass
          ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w b)) =
      (∏ b ∈ Finset.univ.filter (fun b => ¬ rt.blockAtPending D C b),
        (rt.blockDist B hpos D K x' b).mass
          ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w' b)) := by
  classical
  apply Finset.prod_congr rfl
  intro b hb
  have hbP := (Finset.mem_filter.mp hb).2
  cases b with
  | inl J =>
      have hJIC : J.1 ⊆ rt.I \ C := by
        intro v hv
        have hvID := rt.component_subset_I_sdiff J.2 hv
        have hvI := (Finset.mem_sdiff.mp hvID).1
        have hvD := (Finset.mem_sdiff.mp hvID).2
        exact Finset.mem_sdiff.mpr ⟨hvI, fun hvC => hvD (hCD hvC)⟩
      rw [rt.blockDist_inl_mass_at_blockEquiv B hpos D K x J w,
        rt.blockDist_inl_mass_at_blockEquiv B hpos D K x' J w']
      have hxJ : (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩) =
          (fun v : ↥J.1 => x' ⟨v.1, rt.component_subset_I J.2 v.2⟩) := by
        funext v
        exact hx ⟨v.1, rt.component_subset_I J.2 v.2⟩ (hJIC v.2)
      have hwJ : rt.restrictW w J.1 = rt.restrictW w' J.1 := by
        funext r
        exact hw ⟨r.1, rt.Rset_subset_R J.1 r.2⟩ (rt.Rset_mono hJIC r.2)
      rw [hxJ, hwJ]
  | inr r =>
      have hnotC : r.1 ∉ rt.Rset C := hbP
      have hparentD : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ D :=
        rt.rootParent_mem_of_mem_Rset (r := ⟨r.1, rt.Rset_subset_R D r.2⟩) r.2
      have hparentNotC : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∉ C := by
        intro hpC
        exact hnotC ((rt.mem_Rset_iff_rootParent_mem C
          ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr hpC)
      have hparentIC : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ rt.I \ C :=
        Finset.mem_sdiff.mpr ⟨hDI hparentD, hparentNotC⟩
      have hrIC : r.1 ∈ rt.Rset (rt.I \ C) :=
        (rt.mem_Rset_iff_rootParent_mem (rt.I \ C)
          ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr hparentIC
      rw [rt.blockDist_inr_mass_at_blockEquiv B hpos D K x r w,
        rt.blockDist_inr_mass_at_blockEquiv B hpos D K x' r w']
      rw [hx (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩) hparentIC,
        hw ⟨r.1, rt.Rset_subset_R D r.2⟩ hrIC]

set_option maxHeartbeats 4000000 in
lemma rootLaw_mass_split_at_pending
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D C : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.rootLaw B hpos D K x).mass w =
      (∏ b ∈ Finset.univ.filter (rt.blockAtPending D C),
          (rt.blockDist B hpos D K x b).mass
            ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) w b)) *
        (∏ b ∈ Finset.univ.filter (fun b => ¬ rt.blockAtPending D C b),
          (rt.blockDist B hpos D K x b).mass
            ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) w b)) := by
  classical
  rw [rt.rootLaw_mass]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ)
    (rt.blockAtPending D C)
    (fun b => (rt.blockDist B hpos D K x b).mass
      ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) w b))]

set_option maxHeartbeats 8000000 in
lemma innerLaw_mass_separable
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (v : ↥rt.I) (A : Finset ↥rt.I) (hvA : v ∉ A)
    (hH1 : ((innerGraph rt).induce (insert v A : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert v A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (a : U)
    (x1 x1' : ↥(insert v A : Set ↥rt.I) → U)
    (x2 x2' : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U)
    (hx1 : x1 ⟨v, by simp⟩ = a) (hx1' : x1' ⟨v, by simp⟩ = a)
    (hx2 : x2 ⟨v, by simp [hvA]⟩ = a) (hx2' : x2' ⟨v, by simp [hvA]⟩ = a) :
    (rt.innerLaw B hpos hE).mass
        (fun w : ↥rt.I =>
          if hw : w ∈ (insert v A : Set ↥rt.I) then
            x1 ⟨w, by simpa using hw⟩
          else
            x2 ⟨w, by
              have hwA : w ∉ A := by
                intro hwA
                exact hw (by simp [hwA])
              simp [hwA]⟩) *
      (rt.innerLaw B hpos hE).mass
        (fun w : ↥rt.I =>
          if hw : w ∈ (insert v A : Set ↥rt.I) then
            x1' ⟨w, by simpa using hw⟩
          else
            x2' ⟨w, by
              have hwA : w ∉ A := by
                intro hwA
                exact hw (by simp [hwA])
              simp [hwA]⟩)
      =
    (rt.innerLaw B hpos hE).mass
        (fun w : ↥rt.I =>
          if hw : w ∈ (insert v A : Set ↥rt.I) then
            x1 ⟨w, by simpa using hw⟩
          else
            x2' ⟨w, by
              have hwA : w ∉ A := by
                intro hwA
                exact hw (by simp [hwA])
              simp [hwA]⟩) *
      (rt.innerLaw B hpos hE).mass
        (fun w : ↥rt.I =>
          if hw : w ∈ (insert v A : Set ↥rt.I) then
            x1' ⟨w, by simpa using hw⟩
          else
            x2 ⟨w, by
              have hwA : w ∉ A := by
                intro hwA
                exact hw (by simp [hwA])
              simp [hwA]⟩) := by
  classical
  let combine : (↥(insert v A : Set ↥rt.I) → U) →
      (↥(↑(Finset.univ \ A) : Set ↥rt.I) → U) → (↥rt.I → U) :=
    fun y1 y2 w =>
      if hw : w ∈ (insert v A : Set ↥rt.I) then
        y1 ⟨w, hw⟩
      else
        y2 ⟨w, by
          have hwA : w ∉ A := by
            intro hwA
            exact hw (Set.mem_insert_of_mem v (Finset.mem_coe.mpr hwA))
          exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩)⟩
  have hcol1 : ∀ {x y : ↥(insert v A : Set ↥rt.I)},
      ((innerGraph rt).induce (insert v A : Set ↥rt.I)).Adj x y →
        rt.colour x.1 ≠ rt.colour y.1 := by
    intro x y hxy
    exact rt.colour_proper (show (innerGraph rt).Adj x.1 y.1 from hxy)
  have hcol2 : ∀ {x y : ↥(↑(Finset.univ \ A) : Set ↥rt.I)},
      ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).Adj x y →
        rt.colour x.1 ≠ rt.colour y.1 := by
    intro x y hxy
    exact rt.colour_proper (show (innerGraph rt).Adj x.1 y.1 from hxy)
  let P1 : (↥(insert v A : Set ↥rt.I) → U) → ℝ := fun y =>
    (treeHomLaw ((innerGraph rt).induce (insert v A : Set ↥rt.I)) hH1
      (fun x : ↥(insert v A : Set ↥rt.I) => rt.colour x.1)
      hcol1 B hpos hE).mass y
  let P2 : (↥(↑(Finset.univ \ A) : Set ↥rt.I) → U) → ℝ := fun y =>
    (treeHomLaw ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)) hH2
      (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => rt.colour x.1)
      hcol2 B hpos hE).mass y
  have hrestrict1 : ∀ (y1 : ↥(insert v A : Set ↥rt.I) → U)
      (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U),
      (fun x : ↥(insert v A : Set ↥rt.I) => combine y1 y2 x.1) = y1 := by
    intro y1 y2
    funext x
    simp only [combine]
    rw [dif_pos x.2]
  have hrestrict2 : ∀ (y1 : ↥(insert v A : Set ↥rt.I) → U)
      (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U),
      y1 ⟨v, by simp⟩ = a → y2 ⟨v, by simp [hvA]⟩ = a →
      (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => combine y1 y2 x.1) = y2 := by
    intro y1 y2 hy1 hy2
    funext x
    have hxA : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
    by_cases hxv : x.1 = v
    · subst hxv
      simp only [combine]
      rw [dif_pos (by simp)]
      exact hy1.trans hy2.symm
    · simp only [combine]
      rw [dif_neg (by
        intro hmem
        rcases (Set.mem_insert_iff.mp hmem) with h | h
        · exact hxv h
        · exact hxA (Finset.mem_coe.mp h))]
  have hmass : ∀ (y1 : ↥(insert v A : Set ↥rt.I) → U)
      (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U),
      y1 ⟨v, by simp⟩ = a → y2 ⟨v, by simp [hvA]⟩ = a →
      (rt.innerLaw B hpos hE).mass (combine y1 y2) =
        P1 y1 * P2 y2 / ((LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ)) := by
    intro y1 y2 hy1 hy2
    have hfv : combine y1 y2 v = a := by
      simp only [combine]
      rw [dif_pos (by simp)]
      exact hy1
    have hsplit := rt.innerLaw_mass_split_at_vertex B hpos hE v A hvA hH1 hH2
      hnoCross (combine y1 y2) a hfv
    rw [hsplit]
    have h1 := hrestrict1 y1 y2
    have h2 := hrestrict2 y1 y2 hy1 hy2
    rw [h1, h2]
  calc
    (rt.innerLaw B hpos hE).mass (combine x1 x2) *
        (rt.innerLaw B hpos hE).mass (combine x1' x2')
        = (P1 x1 * P2 x2 / ((LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ))) *
            (P1 x1' * P2 x2' / ((LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ))) := by
              rw [hmass x1 x2 hx1 hx2, hmass x1' x2' hx1' hx2']
    _ = (P1 x1 * P2 x2' / ((LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ))) *
            (P1 x1' * P2 x2 / ((LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ))) := by
              ring
    _ = (rt.innerLaw B hpos hE).mass (combine x1 x2') *
            (rt.innerLaw B hpos hE).mass (combine x1' x2) := by
              rw [hmass x1 x2' hx1 hx2', hmass x1' x2 hx1' hx2]

lemma sum_pi_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    ∑ a : U, rt.pi B hpos hE D K hU uI yI f z a ≤ 1 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  have hsum : ∑ a : U, rt.pi B hpos hE D K hU uI yI f z a =
      ∑ a : U, LeafCondition.condProb p
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (Finset.univ.filter (fun ω : rt.Sample U => ω.1 uI = a)) := by
    apply Finset.sum_congr rfl
    intro a _
    rfl
  rw [hsum]
  have hfib := condProb_eq_sum_condProb_fiber p
    (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
    Finset.univ (ι := U) (X := fun ω : rt.Sample U => ω.1 uI)
  have hfib' : LeafCondition.condProb p
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z) Finset.univ =
      ∑ a : U, LeafCondition.condProb p
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (Finset.univ.filter (fun ω : rt.Sample U => ω.1 uI = a)) := by
    simpa using hfib
  have hsum2 : ∑ a : U, LeafCondition.condProb p
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (Finset.univ.filter (fun ω : rt.Sample U => ω.1 uI = a)) =
      LeafCondition.condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z) Finset.univ := by
    rw [hfib']
  rw [hsum2]
  exact condProb_univ_le_one p
    (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)

lemma sum_condZ_W_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) :
    ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
      rt.condZ_W B hpos hE D K hU yI f z ≤ 1 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  have hsum : ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
        rt.condZ_W B hpos hE D K hU yI f z =
      ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
        LeafCondition.condProb p (rt.eventW D hU f)
          (Finset.univ.filter (fun ω : rt.Sample U =>
            rt.zOnB Uset yI.1 ω.1 = z)) := by
    apply Finset.sum_congr rfl
    intro z _
    rfl
  rw [hsum]
  have hfib := condProb_eq_sum_condProb_fiber p (rt.eventW D hU f)
    Finset.univ (ι := ↥(rt.Bset Uset \ {yI.1}) → U)
    (X := fun ω : rt.Sample U => rt.zOnB Uset yI.1 ω.1)
  have hfib' : LeafCondition.condProb p (rt.eventW D hU f) Finset.univ =
      ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
        LeafCondition.condProb p (rt.eventW D hU f)
          (Finset.univ.filter (fun ω : rt.Sample U =>
            rt.zOnB Uset yI.1 ω.1 = z)) := by
    simpa using hfib
  have hsum2 : ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
        LeafCondition.condProb p (rt.eventW D hU f)
          (Finset.univ.filter (fun ω : rt.Sample U =>
            rt.zOnB Uset yI.1 ω.1 = z)) =
      LeafCondition.condProb p (rt.eventW D hU f) Finset.univ := by
    rw [hfib']
  rw [hsum2]
  exact condProb_univ_le_one p (rt.eventW D hU f)

set_option maxHeartbeats 8000000 in
lemma sum_Q0_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) :
    ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
      ∑ a1 : U, ∑ a2 : U,
        rt.condZ_W B hpos hE D K hU yI f z *
          rt.pi B hpos hE D K hU uI yI f z a1 *
          rt.pi B hpos hE D K hU uI yI f z a2 ≤ 1 := by
  classical
  have hfactor : ∀ z : ↥(rt.Bset Uset \ {yI.1}) → U,
      ∑ a1 : U, ∑ a2 : U,
        rt.condZ_W B hpos hE D K hU yI f z *
          rt.pi B hpos hE D K hU uI yI f z a1 *
          rt.pi B hpos hE D K hU uI yI f z a2 =
      rt.condZ_W B hpos hE D K hU yI f z *
        (∑ a1 : U, rt.pi B hpos hE D K hU uI yI f z a1) *
        (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2) := by
    intro z
    have hss := Finset.sum_mul_sum (s := Finset.univ) (t := Finset.univ)
      (f := fun a1 : U => rt.condZ_W B hpos hE D K hU yI f z *
        rt.pi B hpos hE D K hU uI yI f z a1)
      (g := fun a2 : U => rt.pi B hpos hE D K hU uI yI f z a2)
    calc
      ∑ a1 : U, ∑ a2 : U,
          rt.condZ_W B hpos hE D K hU yI f z *
            rt.pi B hpos hE D K hU uI yI f z a1 *
            rt.pi B hpos hE D K hU uI yI f z a2
          = (∑ a1 : U,
              rt.condZ_W B hpos hE D K hU yI f z *
                rt.pi B hpos hE D K hU uI yI f z a1) *
              (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2) :=
              hss.symm
      _ = rt.condZ_W B hpos hE D K hU yI f z *
              (∑ a1 : U, rt.pi B hpos hE D K hU uI yI f z a1) *
              (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2) := by
              rw [← Finset.mul_sum]
  calc
    ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
        ∑ a1 : U, ∑ a2 : U,
          rt.condZ_W B hpos hE D K hU yI f z *
            rt.pi B hpos hE D K hU uI yI f z a1 *
            rt.pi B hpos hE D K hU uI yI f z a2
        = ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
            rt.condZ_W B hpos hE D K hU yI f z *
              (∑ a1 : U, rt.pi B hpos hE D K hU uI yI f z a1) *
              (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2) := by
            apply Finset.sum_congr rfl
            intro z _
            exact hfactor z
    _ ≤ ∑ z : ↥(rt.Bset Uset \ {yI.1}) → U,
          rt.condZ_W B hpos hE D K hU yI f z := by
          apply Finset.sum_le_sum
          intro z _
          have h1 := rt.sum_pi_le_one B hpos hE D K hU uI yI f z
          have h2 := rt.sum_pi_le_one B hpos hE D K hU uI yI f z
          have hs1 : 0 ≤ ∑ a1 : U,
              rt.pi B hpos hE D K hU uI yI f z a1 :=
            Finset.sum_nonneg (fun a _ => rt.pi_nonneg B hpos hE D K hU uI yI f z a)
          have hs2 : 0 ≤ ∑ a2 : U,
              rt.pi B hpos hE D K hU uI yI f z a2 :=
            Finset.sum_nonneg (fun a _ => rt.pi_nonneg B hpos hE D K hU uI yI f z a)
          have hc : 0 ≤ rt.condZ_W B hpos hE D K hU yI f z :=
            rt.condZ_W_nonneg B hpos hE D K hU yI f z
          have hc1 : rt.condZ_W B hpos hE D K hU yI f z *
              (∑ a1 : U, rt.pi B hpos hE D K hU uI yI f z a1) ≤
              rt.condZ_W B hpos hE D K hU yI f z := by
            have := mul_le_mul_of_nonneg_left h1 hc
            simpa using this
          have hc2 : rt.condZ_W B hpos hE D K hU yI f z *
              (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2) ≤
              rt.condZ_W B hpos hE D K hU yI f z := by
            have := mul_le_mul_of_nonneg_left h2 hc
            simpa using this
          calc
            rt.condZ_W B hpos hE D K hU yI f z *
                (∑ a1 : U, rt.pi B hpos hE D K hU uI yI f z a1) *
                (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2)
                ≤ rt.condZ_W B hpos hE D K hU yI f z *
                    (∑ a2 : U, rt.pi B hpos hE D K hU uI yI f z a2) := by
                  exact mul_le_mul_of_nonneg_right hc1 hs2
            _ ≤ rt.condZ_W B hpos hE D K hU yI f z := hc2
    _ ≤ 1 := rt.sum_condZ_W_le_one B hpos hE D K hU yI f

set_option maxHeartbeats 30000000 in
theorem innerPhaseLaw_mass_rectangle
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (C : Finset V) (hCD : C ⊆ D) (hCI : C ⊆ rt.I)
    (v : ↥rt.I) (hvC : v.1 ∈ C)
    (A : Finset ↥rt.I) (hvA : v ∉ A)
    (hC : ∀ x : ↥rt.I, x ∈ (insert v A : Set ↥rt.I) ↔ x.1 ∈ C)
    (hH1 : ((innerGraph rt).induce (insert v A : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert v A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (a : U)
    (x1 x1' : ↥(insert v A : Set ↥rt.I) → U)
    (x2 x2' : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U)
    (hx1 : x1 ⟨v, by simp⟩ = a) (hx1' : x1' ⟨v, by simp⟩ = a)
    (hx2 : x2 ⟨v, by simp [hvA]⟩ = a) (hx2' : x2' ⟨v, by simp [hvA]⟩ = a)
    (w1 w1' : ↥(rt.Rset C) → U)
    (w2 w2' : ↥(rt.Rset (rt.I \ C)) → U) :
    (rt.innerPhaseLaw B hpos hE D K).mass
        (rt.combineAt v A x1 x2, rt.combineWAtPending C w1 w2) *
      (rt.innerPhaseLaw B hpos hE D K).mass
        (rt.combineAt v A x1' x2', rt.combineWAtPending C w1' w2')
      =
    (rt.innerPhaseLaw B hpos hE D K).mass
        (rt.combineAt v A x1 x2', rt.combineWAtPending C w1 w2') *
      (rt.innerPhaseLaw B hpos hE D K).mass
        (rt.combineAt v A x1' x2, rt.combineWAtPending C w1' w2) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let D0 : ℝ := (LeafCondition.deg B.G a : ℝ) / (ecard B.G : ℝ)
  have hcol1 : ∀ {x y : ↥(insert v A : Set ↥rt.I)},
      ((innerGraph rt).induce (insert v A : Set ↥rt.I)).Adj x y →
        rt.colour x.1 ≠ rt.colour y.1 := by
    intro x y hxy
    exact rt.colour_proper (show (innerGraph rt).Adj x.1 y.1 from hxy)
  have hcol2 : ∀ {x y : ↥(↑(Finset.univ \ A) : Set ↥rt.I)},
      ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).Adj x y →
        rt.colour x.1 ≠ rt.colour y.1 := by
    intro x y hxy
    exact rt.colour_proper (show (innerGraph rt).Adj x.1 y.1 from hxy)
  let P1 : (↥(insert v A : Set ↥rt.I) → U) → ℝ := fun y =>
    (treeHomLaw ((innerGraph rt).induce (insert v A : Set ↥rt.I)) hH1
      (fun x : ↥(insert v A : Set ↥rt.I) => rt.colour x.1)
      hcol1 B hpos hE).mass y
  let P2 : (↥(↑(Finset.univ \ A) : Set ↥rt.I) → U) → ℝ := fun y =>
    (treeHomLaw ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)) hH2
      (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => rt.colour x.1)
      hcol2 B hpos hE).mass y
  let atC : (↥rt.I → U) → (↥rt.R → U) → ℝ := fun x w =>
    ∏ b ∈ Finset.univ.filter (rt.blockAtPending D C),
      (rt.blockDist B hpos D K x b).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w b)
  let outP : (↥rt.I → U) → (↥rt.R → U) → ℝ := fun x w =>
    ∏ b ∈ Finset.univ.filter (fun b => ¬ rt.blockAtPending D C b),
      (rt.blockDist B hpos D K x b).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w b)
  have hphase : ∀ (x : ↥rt.I → U) (w : ↥rt.R → U),
      p.mass (x, w) =
        (rt.innerLaw B hpos hE).mass x *
          (rt.rootLaw B hpos D K x).mass w := by
    intro x w
    dsimp only [p]
    change (rt.phaseLaw B hpos D K (rt.innerLaw B hpos hE)).mass (x, w) =
      (rt.innerLaw B hpos hE).mass x * (rt.rootLaw B hpos D K x).mass w
    exact rt.phaseLaw_mass B hpos D K (rt.innerLaw B hpos hE) x w
  have hrestrict1 : ∀ (y1 : ↥(insert v A : Set ↥rt.I) → U)
      (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U),
      (fun x : ↥(insert v A : Set ↥rt.I) => rt.combineAt v A y1 y2 x.1) = y1 := by
    intro y1 y2
    funext x
    dsimp only [combineAt]
    rw [dif_pos x.2]
  have hrestrict2 : ∀ (y1 : ↥(insert v A : Set ↥rt.I) → U)
      (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U),
      y1 ⟨v, by simp⟩ = a → y2 ⟨v, by simp [hvA]⟩ = a →
      (fun x : ↥(↑(Finset.univ \ A) : Set ↥rt.I) => rt.combineAt v A y1 y2 x.1) = y2 := by
    intro y1 y2 hy1 hy2
    funext x
    have hxA : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
    by_cases hxv : x.1 = v
    · subst hxv
      dsimp only [combineAt]
      rw [dif_pos (by simp)]
      exact hy1.trans hy2.symm
    · dsimp only [combineAt]
      rw [dif_neg (by
        intro hmem
        rcases (Set.mem_insert_iff.mp hmem) with h | h
        · exact hxv h
        · exact hxA (Finset.mem_coe.mp h))]
  have hmass : ∀ (y1 : ↥(insert v A : Set ↥rt.I) → U)
      (y2 : ↥(↑(Finset.univ \ A) : Set ↥rt.I) → U),
      y1 ⟨v, by simp⟩ = a → y2 ⟨v, by simp [hvA]⟩ = a →
      (rt.innerLaw B hpos hE).mass (rt.combineAt v A y1 y2) =
        P1 y1 * P2 y2 / D0 := by
    intro y1 y2 hy1 hy2
    have hfv : rt.combineAt v A y1 y2 v = a := by
      dsimp only [combineAt]
      rw [dif_pos (by simp)]
      exact hy1
    have hsplit := rt.innerLaw_mass_split_at_vertex B hpos hE v A hvA hH1 hH2
      hnoCross (rt.combineAt v A y1 y2) a hfv
    rw [hsplit]
    have h1 := hrestrict1 y1 y2
    have h2 := hrestrict2 y1 y2 hy1 hy2
    rw [h1, h2]
  let x12 := rt.combineAt v A x1 x2
  let x1'2' := rt.combineAt v A x1' x2'
  let x12' := rt.combineAt v A x1 x2'
  let x1'2 := rt.combineAt v A x1' x2
  let w12 := rt.combineWAtPending C w1 w2
  let w1'2' := rt.combineWAtPending C w1' w2'
  let w12' := rt.combineWAtPending C w1 w2'
  let w1'2 := rt.combineWAtPending C w1' w2
  have hatC1 : atC x12 w12 = atC x12' w12' := by
    have hx : ∀ u : ↥rt.I, u.1 ∈ C → x12 u = x12' u :=
      rt.combineAt_agree_on_C v A C hC x1 x1 x2 x2' (fun _ => rfl)
    have hw : ∀ r : ↥rt.R, r.1 ∈ rt.Rset C → w12 r = w12' r :=
      rt.combineWAtPending_agree_on_Rset C w1 w1 w2 w2' (fun _ => rfl)
    exact rt.rootProduct_atC_congr B hpos D C K x12 x12' w12 w12' hx hw
  have hatC2 : atC x1'2' w1'2' = atC x1'2 w1'2 := by
    have hx : ∀ u : ↥rt.I, u.1 ∈ C → x1'2' u = x1'2 u :=
      rt.combineAt_agree_on_C v A C hC x1' x1' x2' x2 (fun _ => rfl)
    have hw : ∀ r : ↥rt.R, r.1 ∈ rt.Rset C → w1'2' r = w1'2 r :=
      rt.combineWAtPending_agree_on_Rset C w1' w1' w2' w2 (fun _ => rfl)
    exact rt.rootProduct_atC_congr B hpos D C K x1'2' x1'2 w1'2' w1'2 hx hw
  have hout1 : outP x12 w12 = outP x1'2 w1'2 := by
    have hx : ∀ u : ↥rt.I, u.1 ∈ rt.I \ C → x12 u = x1'2 u :=
      rt.combineAt_agree_outside v A C hC x1 x1' x2 x2 (fun _ => rfl)
    have hw : ∀ r : ↥rt.R, r.1 ∈ rt.Rset (rt.I \ C) → w12 r = w1'2 r :=
      rt.combineWAtPending_agree_outside C w1 w1' w2 w2 (fun _ => rfl)
    exact rt.rootProduct_outside_congr B hpos D C hDI hCD K x12 x1'2 w12 w1'2 hx hw
  have hout2 : outP x12' w12' = outP x1'2' w1'2' := by
    have hx : ∀ u : ↥rt.I, u.1 ∈ rt.I \ C → x12' u = x1'2' u :=
      rt.combineAt_agree_outside v A C hC x1 x1' x2' x2' (fun _ => rfl)
    have hw : ∀ r : ↥rt.R, r.1 ∈ rt.Rset (rt.I \ C) → w12' r = w1'2' r :=
      rt.combineWAtPending_agree_outside C w1 w1' w2' w2' (fun _ => rfl)
    exact rt.rootProduct_outside_congr B hpos D C hDI hCD K x12' x1'2' w12' w1'2' hx hw
  have e12 : p.mass (x12, w12) =
      (P1 x1 * P2 x2 / D0) * (atC x12 w12 * outP x12 w12) := by
    rw [hphase x12 w12, hmass x1 x2 hx1 hx2,
      rt.rootLaw_mass_split_at_pending B hpos D C K x12 w12]
  have e1'2' : p.mass (x1'2', w1'2') =
      (P1 x1' * P2 x2' / D0) * (atC x1'2' w1'2' * outP x1'2' w1'2') := by
    rw [hphase x1'2' w1'2', hmass x1' x2' hx1' hx2',
      rt.rootLaw_mass_split_at_pending B hpos D C K x1'2' w1'2']
  have e12' : p.mass (x12', w12') =
      (P1 x1 * P2 x2' / D0) * (atC x12' w12' * outP x12' w12') := by
    rw [hphase x12' w12', hmass x1 x2' hx1 hx2',
      rt.rootLaw_mass_split_at_pending B hpos D C K x12' w12']
  have e1'2 : p.mass (x1'2, w1'2) =
      (P1 x1' * P2 x2 / D0) * (atC x1'2 w1'2 * outP x1'2 w1'2) := by
    rw [hphase x1'2 w1'2, hmass x1' x2 hx1' hx2,
      rt.rootLaw_mass_split_at_pending B hpos D C K x1'2 w1'2]
  calc
    p.mass (x12, w12) * p.mass (x1'2', w1'2')
        = ((P1 x1 * P2 x2 / D0) * (atC x12 w12 * outP x12 w12)) *
            ((P1 x1' * P2 x2' / D0) *
              (atC x1'2' w1'2' * outP x1'2' w1'2')) := by
              rw [e12, e1'2']
    _ = ((P1 x1 * P2 x2' / D0) * (atC x12' w12' * outP x12' w12')) *
            ((P1 x1' * P2 x2 / D0) *
              (atC x1'2 w1'2 * outP x1'2 w1'2)) := by
              rw [hatC1, hatC2, hout1, hout2]
              ring
    _ = p.mass (x12', w12') * p.mass (x1'2, w1'2) := by
              rw [e12', e1'2]

set_option maxHeartbeats 10000000 in
lemma sidePhaseMass_rectangle
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (C : Finset V) (hCD : C ⊆ D) (hCI : C ⊆ rt.I)
    (v : ↥rt.I) (hvC : v.1 ∈ C)
    (A : Finset ↥rt.I) (hvA : v ∉ A)
    (hC : ∀ x : ↥rt.I, x ∈ (insert v A : Set ↥rt.I) ↔ x.1 ∈ C)
    (hH1 : ((innerGraph rt).induce (insert v A : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert v A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (a : U) :
    let f : rt.Side1 v A C a × rt.Side2 v A C a hvA → ℝ := fun p =>
      (rt.innerPhaseLaw B hpos hE D K).mass
        (rt.combineAt v A p.1.1.1 p.2.1.1,
          rt.combineWAtPending C p.1.2 p.2.2)
    ∀ (α α' : rt.Side1 v A C a) (β β' : rt.Side2 v A C a hvA),
      f (α, β) * f (α', β') = f (α, β') * f (α', β) := by
  classical
  intro f α α' β β'
  exact rt.innerPhaseLaw_mass_rectangle B hpos hE D hDI K C hCD hCI v hvC
    A hvA hC hH1 hH2 hnoCross a
    α.1.1 α'.1.1 β.1.1 β'.1.1 α.1.2 α'.1.2 β.1.2 β'.1.2
    α.2 α'.2 β.2 β'.2

set_option maxHeartbeats 8000000 in
lemma prob_eq_sum_equiv
    {Ω A B : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (P : Ω → Prop) [DecidablePred P]
    (p : FinProb Ω) (e : {ω : Ω // P ω} ≃ A × B)
    (E : Finset Ω) (hE : ∀ ω, ω ∈ E → P ω)
    (U : Finset A) (V : Finset B)
    (hUV : ∀ α β, (e.symm (α, β)).1 ∈ E ↔ α ∈ U ∧ β ∈ V)
    (f : A → B → ℝ) (hf : ∀ α β, f α β = p.mass (e.symm (α, β)).1) :
    p.prob E = ∑ α ∈ U, ∑ β ∈ V, f α β := by
  classical
  let E' : Finset {ω : Ω // P ω} := Finset.univ.filter (fun ω => ω.1 ∈ E)
  have himage : E = E'.image Subtype.val := by
    ext ω
    constructor
    · intro hω
      refine Finset.mem_image.mpr ⟨⟨ω, hE ω hω⟩, ?_, rfl⟩
      simp [E', hω]
    · intro hω
      rcases Finset.mem_image.mp hω with ⟨ω', hω', hEq⟩
      rw [← hEq]
      exact (Finset.mem_filter.mp hω').2
  have hprob : p.prob E = ∑ ω ∈ E', p.mass ω.1 := by
    unfold FinProb.prob
    rw [himage, Finset.sum_image]
    intro x _ y _ hxy
    exact Subtype.ext hxy
  have hset : ∀ ω : {ω : Ω // P ω}, ω ∈ E' ↔ e ω ∈ U.product V := by
    intro ω
    have h := hUV (e ω).1 (e ω).2
    rw [e.symm_apply_apply] at h
    simpa [E', Finset.mem_product] using h
  have hsum : (∑ ω ∈ E', p.mass ω.1) =
      ∑ q ∈ U.product V, p.mass (e.symm q).1 := by
    refine Finset.sum_equiv e hset
      (f := fun ω : {ω : Ω // P ω} => p.mass ω.1)
      (g := fun q : A × B => p.mass (e.symm q).1) ?_
    intro ω _
    rw [e.symm_apply_apply]
  rw [hprob, hsum]
  calc
    ∑ q ∈ U.product V, p.mass (e.symm q).1
        = ∑ α ∈ U, ∑ β ∈ V, p.mass (e.symm (α, β)).1 :=
          Finset.sum_product U V (fun q : A × B => p.mass (e.symm q).1)
    _ = ∑ α ∈ U, ∑ β ∈ V, f α β := by
          apply Finset.sum_congr rfl
          intro α _
          apply Finset.sum_congr rfl
          intro β _
          rw [hf α β]

noncomputable def eventS1 (v : ↥rt.I) (A : Finset ↥rt.I)
    (x1 : ↥(insert v A : Set ↥rt.I) → U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    (fun s : ↥(insert v A : Set ↥rt.I) => ω.1 s.1) = x1)

noncomputable def eventOutside (D C : Finset V) (hDI : D ⊆ rt.I)
    (xOut : ↥(D \ C) → U)
    (wOut : ↥(rt.Rset (rt.I \ C)) → U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    (fun u : ↥(D \ C) =>
      ω.1 ⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩) = xOut ∧
      rt.restrictRset (rt.I \ C) ω.2 = wOut)


set_option maxHeartbeats 30000000 in
theorem phaseLaw_cond_indep_outside
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (C : Finset V) (hCD : C ⊆ D) (hCI : C ⊆ rt.I)
    (v : ↥rt.I) (hvC : v.1 ∈ C)
    (A : Finset ↥rt.I) (hvA : v ∉ A)
    (hC : ∀ x : ↥rt.I, x ∈ (insert v A : Set ↥rt.I) ↔ x.1 ∈ C)
    (hH1 : ((innerGraph rt).induce (insert v A : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert v A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (a : U)
    (x1 : ↥(insert v A : Set ↥rt.I) → U) (hx1 : x1 ⟨v, by simp⟩ = a)
    (xOut : ↥(D \ C) → U)
    (wOut : ↥(rt.Rset (rt.I \ C)) → U) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.eventS1 v A x1 ∩ rt.eventOutside D C hDI xOut wOut) *
      (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventXy v a)
      =
    (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventS1 v A x1) *
      (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.eventOutside D C hDI xOut wOut ∩ rt.eventXy v a) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let EX := rt.eventS1 v A x1
  let EO := rt.eventOutside D C hDI xOut wOut
  let EY := rt.eventXy v a
  change p.prob (EX ∩ EO) * p.prob EY =
    p.prob EX * p.prob (EO ∩ EY)
  let Atype := rt.Side1 v A C a
  let Btype := rt.Side2 v A C a hvA
  let e : {ω : rt.Sample U // ω.1 v = a} ≃ Atype × Btype :=
    rt.sideEquiv v A C a hvA
  let x1a : {x : ↥(insert v A : Set ↥rt.I) → U // x ⟨v, by simp⟩ = a} :=
    ⟨x1, hx1⟩
  let SA : Finset Atype := Finset.univ.filter (fun α => α.1 = x1a)
  have hmemS2 : ∀ u : ↥(D \ C),
      (⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩ : ↥rt.I) ∈
        (↑(Finset.univ \ A) : Set ↥rt.I) := by
    intro u
    rw [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro huA
    have huNotC : u.1 ∉ C := (Finset.mem_sdiff.mp u.2).2
    exact huNotC ((hC ⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩).mp
      (Set.mem_insert_of_mem v (Finset.mem_coe.mpr huA)))
  let s2Of : ↥(D \ C) → ↥(↑(Finset.univ \ A) : Set ↥rt.I) :=
    fun u => ⟨⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩, hmemS2 u⟩
  let x2OnDminusC : (↥(↑(Finset.univ \ A) : Set ↥rt.I) → U) →
      (↥(D \ C) → U) := fun x2 u => x2 (s2Of u)
  let SB : Finset Btype := Finset.univ.filter (fun β =>
    x2OnDminusC β.1.1 = xOut ∧ β.2 = wOut)
  let f : Atype → Btype → ℝ := fun α β =>
    p.mass (rt.combineAt v A α.1.1 β.1.1,
      rt.combineWAtPending C α.2 β.2)
  have hEX_sub_EY : EX ⊆ EY := by
    intro ω hω
    dsimp only [EX] at hω
    have h := (Finset.mem_filter.mp hω).2
    have hv := congrFun h ⟨v, by simp⟩
    unfold EY eventXy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [hx1] using hv
  have hP_of_EY : ∀ ω : rt.Sample U, ω ∈ EY → ω.1 v = a := by
    intro ω hω
    unfold EY eventXy at hω
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hω
  have hEX_iff : ∀ (α : Atype) (β : Btype),
      (fun s : ↥(insert v A : Set ↥rt.I) =>
        (e.symm (α, β)).1.1 s.1) = x1 ↔ α.1 = x1a := by
    intro α β
    have hxeq : (e.symm (α, β)).1.1 =
        rt.combineAt v A α.1.1 β.1.1 := rfl
    have hL : (fun s : ↥(insert v A : Set ↥rt.I) =>
        (e.symm (α, β)).1.1 s.1) =
        (fun s : ↥(insert v A : Set ↥rt.I) =>
          (rt.combineAt v A α.1.1 β.1.1) s.1) := by
      funext s
      rw [hxeq]
    rw [hL, rt.combineAt_restrict_left]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  have hEO_iff : ∀ (α : Atype) (β : Btype),
      ((fun u : ↥(D \ C) =>
          (e.symm (α, β)).1.1 ⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩) = xOut ∧
        rt.restrictRset (rt.I \ C) (e.symm (α, β)).1.2 = wOut) ↔
        (x2OnDminusC β.1.1 = xOut ∧ β.2 = wOut) := by
    intro α β
    have hxeq : (e.symm (α, β)).1.1 =
        rt.combineAt v A α.1.1 β.1.1 := rfl
    have hweq : (e.symm (α, β)).1.2 =
        rt.combineWAtPending C α.2 β.2 := rfl
    have hrest : (fun u : ↥(D \ C) =>
        (rt.combineAt v A α.1.1 β.1.1)
          ⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩) =
        x2OnDminusC β.1.1 := by
      funext u
      have hc := congrFun
        (rt.combineAt_restrict_right v A hvA α.1.1 β.1.1 a α.1.2 β.1.2)
        (s2Of u)
      simpa [s2Of, x2OnDminusC] using hc
    have hw := rt.restrictRset_combineWAtPending_outside C α.2 β.2
    rw [hxeq, hweq, hrest, hw]
  have hEX_mem : ∀ (α : Atype) (β : Btype),
      (e.symm (α, β)).1 ∈ EX ↔ α.1 = x1a := by
    intro α β
    unfold EX eventS1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hEX_iff α β
  have hEO_mem : ∀ (α : Atype) (β : Btype),
      (e.symm (α, β)).1 ∈ EO ↔
        (x2OnDminusC β.1.1 = xOut ∧ β.2 = wOut) := by
    intro α β
    unfold EO eventOutside
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hEO_iff α β
  have hEXO : ∀ (α : Atype) (β : Btype),
      (e.symm (α, β)).1 ∈ EX ∩ EO ↔ α ∈ SA ∧ β ∈ SB := by
    intro α β
    rw [Finset.mem_inter, hEX_mem α β, hEO_mem α β]
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and]
  have hEX_only : ∀ (α : Atype) (β : Btype),
      (e.symm (α, β)).1 ∈ EX ↔ α ∈ SA := by
    intro α β
    rw [hEX_mem α β]
    simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
  have hEY_side : ∀ (α : Atype) (β : Btype),
      (e.symm (α, β)).1 ∈ EY := by
    intro α β
    have hxeq : (e.symm (α, β)).1.1 =
        rt.combineAt v A α.1.1 β.1.1 := rfl
    have hY : (rt.combineAt v A α.1.1 β.1.1) v = a := by
      dsimp only [combineAt]
      rw [dif_pos (by simp)]
      exact α.1.2
    unfold EY eventXy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hxeq]
    exact hY
  have hEO_only : ∀ (α : Atype) (β : Btype),
      (e.symm (α, β)).1 ∈ EO ∩ EY ↔ β ∈ SB := by
    intro α β
    rw [Finset.mem_inter, hEO_mem α β]
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and,
      hEY_side α β, and_true]
  have hrect : ∀ (α α' : Atype) (β β' : Btype),
      f α β * f α' β' = f α β' * f α' β := by
    have h := rt.sidePhaseMass_rectangle B hpos hE D hDI K C hCD hCI v hvC
      A hvA hC hH1 hH2 hnoCross a
    dsimp only at h
    intro α α' β β'
    dsimp only [f]
    exact h α α' β β'
  have hP1 : p.prob (EX ∩ EO) = ∑ α ∈ SA, ∑ β ∈ SB, f α β := by
    refine prob_eq_sum_equiv
      (P := fun ω : rt.Sample U => ω.1 v = a) (p := p) (e := e)
      (E := EX ∩ EO) ?_ SA SB ?_ f ?_
    · intro ω hω
      exact hP_of_EY ω (hEX_sub_EY (Finset.mem_inter.mp hω).1)
    · exact hEXO
    · intro α β
      rfl
  have hP2 : p.prob EX = ∑ α ∈ SA, ∑ β : Btype, f α β := by
    refine prob_eq_sum_equiv
      (P := fun ω : rt.Sample U => ω.1 v = a) (p := p) (e := e)
      (E := EX) ?_ SA Finset.univ ?_ f ?_
    · intro ω hω
      exact hP_of_EY ω (hEX_sub_EY hω)
    · intro α β
      rw [hEX_only α β]
      simp
    · intro α β
      rfl
  have hP3 : p.prob (EO ∩ EY) = ∑ α : Atype, ∑ β ∈ SB, f α β := by
    refine prob_eq_sum_equiv
      (P := fun ω : rt.Sample U => ω.1 v = a) (p := p) (e := e)
      (E := EO ∩ EY) ?_ Finset.univ SB ?_ f ?_
    · intro ω hω
      exact hP_of_EY ω (Finset.mem_inter.mp hω).2
    · intro α β
      rw [hEO_only α β]
      simp
    · intro α β
      rfl
  have hP4 : p.prob EY = ∑ α : Atype, ∑ β : Btype, f α β := by
    refine prob_eq_sum_equiv
      (P := fun ω : rt.Sample U => ω.1 v = a) (p := p) (e := e)
      (E := EY) ?_ Finset.univ Finset.univ ?_ f ?_
    · intro ω hω
      exact hP_of_EY ω hω
    · intro α β
      simp only [Finset.mem_univ, and_true, true_and]
      exact ⟨fun _ => trivial, fun _ => hEY_side α β⟩
    · intro α β
      rfl
  have hsum := LeafCondition.rectangle_sum_identity (f := f) (h := hrect) (SA := SA) (SB := SB)
  rw [hP1, hP2, hP3, hP4]
  exact hsum

end LeafRootedTree

end LeafCondition
