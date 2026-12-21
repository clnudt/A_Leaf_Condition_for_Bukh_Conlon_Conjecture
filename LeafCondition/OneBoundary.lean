import LeafCondition.SmallTree
import LeafCondition.ComponentPartition
import Mathlib

/-!
# The one-boundary case

If a component `U` of `T[I \ D]` has a single boundary vertex, then `T[I \ U]`
is connected and gives the smaller rooted tree used in Lemma 3.2.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- If `Bset U = {y}`, then every path inside `T[I]` between vertices of
`I \ U` avoids `U`; hence `T[I \ U]` is connected. -/
lemma connected_induce_sdiff_of_Bset_card_one {U : Finset V}
    (hbound : (rt.Bset U).card = 1) :
    (rt.G.induce ((rt.I \ U : Finset V) : Set V)).Connected := by
  classical
  have hy : ∃ y : V, rt.Bset U = {y} := Finset.card_eq_one.mp hbound
  let y : V := Classical.choose hy
  have hBset : rt.Bset U = {y} := Classical.choose_spec hy
  have hyB : y ∈ rt.Bset U := by
    rw [hBset]
    simp
  have hyI : y ∈ rt.I := (rt.mem_Bset.mp hyB).1
  have hyU : y ∉ U := (rt.mem_Bset.mp hyB).2.1
  have hyV : y ∈ rt.I \ U := Finset.mem_sdiff.mpr ⟨hyI, hyU⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let base : ↥((rt.I \ U : Finset V) : Set V) := ⟨y, by simpa using hyV⟩
  refine ⟨base, ?_⟩
  intro x
  have hxI : x.1 ∈ rt.I := (Finset.mem_sdiff.mp x.2).1
  have hxU : x.1 ∉ U := (Finset.mem_sdiff.mp x.2).2
  obtain ⟨p, hp⟩ := rt.isTree.connected.exists_isPath x.1 y
  have hpI : ∀ z ∈ p.support, z ∈ rt.I := rt.support_subset_I hxI hyI hp
  have hpAvoid : ∀ z ∈ p.support, z ∉ U := by
    intro z hz hzU
    have hzI : z ∈ rt.I := hpI z hz
    obtain ⟨i, hzi, hi_le⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    let P : ℕ → Prop := fun j => j ≤ p.length ∧ p.getVert j ∈ U
    have hPex : ∃ j, P j := ⟨i, hi_le, by rwa [hzi]⟩
    let j := Nat.find hPex
    have hj : P j := Nat.find_spec hPex
    have hjmin : ∀ k < j, ¬ P k := by
      intro k hk hPk
      exact Nat.find_min hPex hk hPk
    have hjpos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have hxUmem : p.getVert 0 ∈ U := by
        rw [hj0] at hj
        exact hj.2
      rw [SimpleGraph.Walk.getVert_zero] at hxUmem
      exact hxU hxUmem
    have hprevNotU : p.getVert (j - 1) ∉ U := by
      intro hprevU
      have hprevP : P (j - 1) := ⟨by omega, hprevU⟩
      exact hjmin (j - 1) (by omega) hprevP
    have hprevI : p.getVert (j - 1) ∈ rt.I :=
      hpI (p.getVert (j - 1)) (p.getVert_mem_support (j - 1))
    have hadj : rt.G.Adj (p.getVert (j - 1)) (p.getVert j) := by
      have := p.adj_getVert_succ (i := j - 1) (by omega)
      rwa [Nat.sub_add_cancel hjpos] at this
    have hprevB : p.getVert (j - 1) ∈ rt.Bset U :=
      rt.mem_Bset.mpr ⟨hprevI, hprevNotU, p.getVert j, hj.2, hadj.symm⟩
    have hprevBset : p.getVert (j - 1) ∈ ({y} : Finset V) := by
      rwa [← hBset]
    have hprevY : p.getVert (j - 1) = y := by simpa using hprevBset
    have hlast : p.getVert p.length = y := SimpleGraph.Walk.getVert_length p
    have hjeq : j - 1 = p.length :=
      hp.getVert_injOn ((Nat.sub_le j 1).trans hj.1) (le_refl p.length)
        (by rw [hprevY, hlast])
    have h1 : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
    have h2 : p.length + 1 = j := by rwa [hjeq] at h1
    have hjl : j ≤ p.length := hj.1
    have h3 : p.length + 1 ≤ p.length := by
      rwa [← h2] at hjl
    exact Nat.not_succ_le_self p.length h3
  have hpV : ∀ z ∈ p.support, z ∈ (rt.I \ U : Finset V) := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨hpI z hz, hpAvoid z hz⟩
  let q : (rt.G.induce ((rt.I \ U : Finset V) : Set V)).Walk x base :=
    SimpleGraph.Walk.induce ((rt.I \ U : Finset V) : Set V) p hpV
  exact q.reachable.symm

noncomputable def oneBoundarySmallTree {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    LeafRootedTree (rt.smallVertex (rt.I \ U)) :=
  rt.smallTree (rt.I \ U)
    (by
      obtain ⟨y, hBset⟩ := Finset.card_eq_one.mp hbound
      have hyB : y ∈ rt.Bset U := by
        rw [hBset]
        simp
      exact ⟨y, Finset.mem_sdiff.mpr ⟨(rt.mem_Bset.mp hyB).1,
        (rt.mem_Bset.mp hyB).2.1⟩⟩)
    Finset.sdiff_subset
    (rt.connected_induce_sdiff_of_Bset_card_one hbound)
    (fun v hv => hadm.2.1 v (Finset.mem_sdiff.mp hv).1)

lemma oneBoundarySmallTree_colour {U : Finset V} {lam : ℝ}
    (hbound : (rt.Bset U).card = 1) (hadm : rt.IsAdmissible lam)
    (x : rt.smallVertex (rt.I \ U)) :
    (rt.oneBoundarySmallTree hbound hadm).colour x = rt.colour x.1 := rfl

lemma oneBoundarySmallTree_isAdmissible {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).IsAdmissible lam := by
  classical
  unfold oneBoundarySmallTree
  exact rt.smallTree_isAdmissible (rt.I \ U)
    (by
      obtain ⟨y, hBset⟩ := Finset.card_eq_one.mp hbound
      have hyB : y ∈ rt.Bset U := by
        rw [hBset]
        simp
      exact ⟨y, Finset.mem_sdiff.mpr ⟨(rt.mem_Bset.mp hyB).1,
        (rt.mem_Bset.mp hyB).2.1⟩⟩)
    Finset.sdiff_subset
    (rt.connected_induce_sdiff_of_Bset_card_one hbound)
    (fun v hv => hadm.2.1 v (Finset.mem_sdiff.mp hv).1) hadm

lemma oneBoundarySmallTree_m_lt {D U : Finset V}
    (hU : U ∈ rt.components D) (hbound : (rt.Bset U).card = 1)
    {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).m < rt.m := by
  classical
  have hVne : (rt.I \ U).Nonempty := by
    obtain ⟨y, hBset⟩ := Finset.card_eq_one.mp hbound
    have hyB : y ∈ rt.Bset U := by
      rw [hBset]
      simp
    exact ⟨y, Finset.mem_sdiff.mpr ⟨(rt.mem_Bset.mp hyB).1,
      (rt.mem_Bset.mp hyB).2.1⟩⟩
  have hVconn := rt.connected_induce_sdiff_of_Bset_card_one hbound
  have hdegV : ∀ v ∈ rt.I \ U, 2 ≤ rt.dR v :=
    fun v hv => hadm.2.1 v (Finset.mem_sdiff.mp hv).1
  let st := rt.oneBoundarySmallTree hbound hadm
  change st.m < rt.m
  have hstI_card : st.m = (rt.I \ U).card := by
    have hcard : st.I.card = (rt.I \ U).card := by
      refine Finset.card_bij (fun x hx => x.1) ?_ ?_ ?_
      · intro x hx
        exact (rt.smallTree_mem_I (rt.I \ U) hVne Finset.sdiff_subset hVconn hdegV x).mp hx
      · intro x1 _ x2 _ h
        exact Subtype.ext h
      · intro v hv
        let x : rt.smallVertex (rt.I \ U) :=
          ⟨v, Finset.mem_union.mpr (Or.inl hv)⟩
        refine ⟨x, ?_, rfl⟩
        exact (rt.smallTree_mem_I (rt.I \ U) hVne Finset.sdiff_subset hVconn hdegV x).mpr hv
    simpa [LeafRootedTree.m] using hcard
  have hUI : U ⊆ rt.I :=
    (rt.component_subset_I_sdiff hU).trans Finset.sdiff_subset
  have hUpos : 0 < U.card := Finset.card_pos.mpr (rt.component_nonempty hU)
  have hd := Finset.card_sdiff_add_card_eq_card hUI
  rw [hstI_card, LeafRootedTree.m]
  omega

/-- The boundary vertex of `U` and a root neighbour of it, used as the inner
vertex and reference root of the one-boundary small tree. -/
structure OneBoundaryData {U : Finset V} (hbound : (rt.Bset U).card = 1)
    {lam : ℝ} (hadm : rt.IsAdmissible lam) where
  y : V
  hyB : y ∈ rt.Bset U
  r : V
  hrR : r ∈ rt.R
  hadj : rt.G.Adj y r

noncomputable def oneBoundaryData {U : Finset V} (hbound : (rt.Bset U).card = 1)
    {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    OneBoundaryData rt hbound hadm := by
  classical
  have hy : ∃ y : V, rt.Bset U = {y} := Finset.card_eq_one.mp hbound
  let y : V := Classical.choose hy
  have hBset : rt.Bset U = {y} := Classical.choose_spec hy
  have hyB : y ∈ rt.Bset U := by
    rw [hBset]
    simp
  have hyI : y ∈ rt.I := (rt.mem_Bset.mp hyB).1
  have hdR : 2 ≤ rt.dR y := hadm.2.1 y hyI
  have hdR' : 2 ≤ (nbrsIn rt.G y rt.R).card := by
    simpa [LeafRootedTree.dR] using hdR
  have hnbrs : 0 < (nbrsIn rt.G y rt.R).card := by omega
  have hnr : ∃ r : V, r ∈ nbrsIn rt.G y rt.R := Finset.card_pos.mp hnbrs
  let r : V := Classical.choose hnr
  have hr : r ∈ nbrsIn rt.G y rt.R := Classical.choose_spec hnr
  have hr' := mem_nbrsIn.mp hr
  exact ⟨y, hyB, r, hr'.2, hr'.1⟩

/-- The boundary vertex of `U`, viewed as an inner vertex of the one-boundary
small tree. -/
noncomputable def oneBoundaryInner {U : Finset V} (hbound : (rt.Bset U).card = 1)
    {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).Inner := by
  classical
  let dat := rt.oneBoundaryData hbound hadm
  have hyI : dat.y ∈ rt.I := (rt.mem_Bset.mp dat.hyB).1
  have hyU : dat.y ∉ U := (rt.mem_Bset.mp dat.hyB).2.1
  have hyS : dat.y ∈ rt.I \ U := Finset.mem_sdiff.mpr ⟨hyI, hyU⟩
  let ySt : rt.smallVertex (rt.I \ U) :=
    ⟨dat.y, Finset.mem_union.mpr (Or.inl hyS)⟩
  have hmem : ySt ∈ (rt.oneBoundarySmallTree hbound hadm).I := by
    show ySt ∈ (rt.smallTree (rt.I \ U) _ _ _ _).I
    rw [rt.smallTree_mem_I]
    exact hyS
  exact ⟨ySt, hmem⟩

/-- A chosen root neighbour of the boundary vertex, viewed as a root of the
one-boundary small tree. -/
noncomputable def oneBoundaryReferenceRoot {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).Root := by
  classical
  let dat := rt.oneBoundaryData hbound hadm
  have hyI : dat.y ∈ rt.I := (rt.mem_Bset.mp dat.hyB).1
  have hyU : dat.y ∉ U := (rt.mem_Bset.mp dat.hyB).2.1
  have hyS : dat.y ∈ rt.I \ U := Finset.mem_sdiff.mpr ⟨hyI, hyU⟩
  have hrRset : dat.r ∈ rt.Rset (rt.I \ U) :=
    rt.mem_Rset.mpr ⟨dat.hrR, dat.y, hyS, dat.hadj⟩
  let rSt : rt.smallVertex (rt.I \ U) :=
    ⟨dat.r, Finset.mem_union.mpr (Or.inr hrRset)⟩
  have hmem : rSt ∈ (rt.oneBoundarySmallTree hbound hadm).R := by
    show rSt ∈ (rt.smallTree (rt.I \ U) _ _ _ _).R
    change rSt ∈ rt.smallRoot (rt.I \ U)
    rw [rt.mem_smallRoot]
    exact hrRset
  exact ⟨rSt, hmem⟩

lemma oneBoundaryReferenceRoot_adj {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).G.Adj
      (rt.oneBoundaryReferenceRoot hbound hadm).1
      (rt.oneBoundaryInner hbound hadm).1 := by
  classical
  change rt.G.Adj (rt.oneBoundaryData hbound hadm).r
    (rt.oneBoundaryData hbound hadm).y
  exact (rt.oneBoundaryData hbound hadm).hadj.symm

lemma oneBoundary_adjacent_colour {U : Finset V} {lam : ℝ}
    (hbound : (rt.Bset U).card = 1) (hadm : rt.IsAdmissible lam)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset U) (u : V) (huy : rt.G.Adj u yI.1) :
    rt.colour u =
      (rt.oneBoundarySmallTree hbound hadm).colour
        (rt.oneBoundaryReferenceRoot hbound hadm).1 := by
  classical
  let dat := rt.oneBoundaryData hbound hadm
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hbound
  have hyz : yI.1 = z := by
    have hmem : yI.1 ∈ ({z} : Finset V) := by rw [← hz]; exact hyB
    exact Finset.mem_singleton.mp hmem
  have hdz : dat.y = z := by
    have hmem : dat.y ∈ ({z} : Finset V) := by rw [← hz]; exact dat.hyB
    exact Finset.mem_singleton.mp hmem
  have hy_eq : yI.1 = dat.y := hyz.trans hdz.symm
  have hry : rt.G.Adj dat.r yI.1 := by
    rw [hy_eq]
    exact dat.hadj.symm
  have h1 : rt.colour u ≠ rt.colour yI.1 := rt.colour_proper huy
  have h2 : rt.colour dat.r ≠ rt.colour yI.1 := rt.colour_proper hry
  have hcol : rt.colour u = rt.colour dat.r := by
    cases hu : rt.colour u <;> cases hr : rt.colour dat.r <;>
      cases hy : rt.colour yI.1 <;> simp_all
  calc
    rt.colour u = rt.colour dat.r := hcol
    _ = rt.colour (rt.oneBoundaryReferenceRoot hbound hadm).1.1 := rfl
    _ = (rt.oneBoundarySmallTree hbound hadm).colour
          (rt.oneBoundaryReferenceRoot hbound hadm).1 :=
        (rt.oneBoundarySmallTree_colour hbound hadm _).symm

lemma oneBoundaryInner_mem_Bset {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundaryInner hbound hadm).1.1 ∈ rt.Bset U :=
  (rt.oneBoundaryData hbound hadm).hyB

lemma oneBoundarySmallTree_mem_I {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam)
    (x : rt.smallVertex (rt.I \ U)) :
    x ∈ (rt.oneBoundarySmallTree hbound hadm).I ↔ x.1 ∈ rt.I \ U := by
  classical
  unfold oneBoundarySmallTree
  exact rt.smallTree_mem_I (rt.I \ U) _ _ _ _ x

lemma oneBoundarySmallTree_mem_R {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam)
    (x : rt.smallVertex (rt.I \ U)) :
    x ∈ (rt.oneBoundarySmallTree hbound hadm).R ↔ x.1 ∈ rt.Rset (rt.I \ U) := by
  classical
  unfold oneBoundarySmallTree
  exact rt.mem_smallRoot

noncomputable def oneBoundaryRootEquiv {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).Root ≃ ↥(rt.Rset (rt.I \ U)) where
  toFun r :=
    ⟨r.1.1, (rt.oneBoundarySmallTree_mem_R hbound hadm r.1).mp r.2⟩
  invFun r :=
    ⟨⟨r.1, Finset.mem_union.mpr (Or.inr r.2)⟩,
      (rt.oneBoundarySmallTree_mem_R hbound hadm
        ⟨r.1, Finset.mem_union.mpr (Or.inr r.2)⟩).mpr r.2⟩
  left_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv r := by
    apply Subtype.ext
    rfl

noncomputable def oneBoundaryInnerEquiv {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.oneBoundarySmallTree hbound hadm).Inner ≃ ↥(rt.I \ U) where
  toFun v :=
    ⟨v.1.1, (rt.oneBoundarySmallTree_mem_I hbound hadm v.1).mp v.2⟩
  invFun v :=
    ⟨⟨v.1, Finset.mem_union.mpr (Or.inl v.2)⟩,
      (rt.oneBoundarySmallTree_mem_I hbound hadm
        ⟨v.1, Finset.mem_union.mpr (Or.inl v.2)⟩).mpr v.2⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    rfl

lemma oneBoundaryRootEquiv_symm_apply {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam)
    (r : ↥(rt.Rset (rt.I \ U))) :
    ((rt.oneBoundaryRootEquiv hbound hadm).symm r).1.1 = r.1 := rfl

lemma oneBoundaryInnerEquiv_symm_apply {U : Finset V}
    (hbound : (rt.Bset U).card = 1) {lam : ℝ} (hadm : rt.IsAdmissible lam)
    (v : ↥(rt.I \ U)) :
    ((rt.oneBoundaryInnerEquiv hbound hadm).symm v).1.1 = v.1 := rfl

end LeafRootedTree

end LeafCondition
