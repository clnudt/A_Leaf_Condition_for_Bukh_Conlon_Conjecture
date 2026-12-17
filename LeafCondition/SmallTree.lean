import LeafCondition.ConnectedI
import LeafCondition.RootedSets
import LeafCondition.BranchGeometry
import LeafCondition.Balance
import Mathlib

/-!
# The smaller rooted tree `S_V`

The rooted tree `T[V ∪ R_V]` used in the one-boundary exclusion argument.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The vertex type of `T[V ∪ R_V]`. -/
noncomputable abbrev smallVertex (S : Finset V) : Type _ :=
  ↥(S ∪ rt.Rset S)

/-- The graph of `T[V ∪ R_V]`. -/
noncomputable def smallGraph (S : Finset V) : SimpleGraph (rt.smallVertex S) where
  Adj x y := rt.G.Adj x.1 y.1
  symm := ⟨fun x y h => h.symm⟩
  loopless := ⟨fun x h => h.ne rfl⟩

/-- The root set of `T[V ∪ R_V]`, viewed as a subset of its vertex type. -/
noncomputable def smallRoot (S : Finset V) : Finset (rt.smallVertex S) :=
  Finset.univ.filter (fun x => x.1 ∈ rt.Rset S)

lemma mem_smallRoot {S : Finset V} {x : rt.smallVertex S} :
    x ∈ rt.smallRoot S ↔ x.1 ∈ rt.Rset S := by
  classical
  simp [smallRoot]

noncomputable def smallInclusion (S : Finset V) :
    (rt.G.induce (S : Set V)) →g rt.smallGraph S where
  toFun x := ⟨x.1, Finset.mem_union.mpr (Or.inl (by simpa using x.2))⟩
  map_rel' := by intro x y hxy; exact hxy

lemma smallTree_connected (S : Finset V) (hS : S.Nonempty)
    (hSconn : (rt.G.induce (S : Set V)).Connected) :
    (rt.smallGraph S).Connected := by
  classical
  obtain ⟨v0, hv0S⟩ := hS
  let base : rt.smallVertex S := ⟨v0, Finset.mem_union.mpr (Or.inl hv0S)⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨base, ?_⟩
  intro w
  by_cases hwS : w.1 ∈ S
  · obtain ⟨p⟩ := hSconn.preconnected ⟨v0, Finset.mem_coe.mpr hv0S⟩
      ⟨w.1, Finset.mem_coe.mpr hwS⟩
    let q : (rt.smallGraph S).Walk base w := p.map (rt.smallInclusion S)
    exact q.reachable
  · have hwRset : w.1 ∈ rt.Rset S := by
      rcases Finset.mem_union.mp w.2 with h | h
      · exact (hwS h).elim
      · exact h
    obtain ⟨_, v, hvS, hvr⟩ := rt.mem_Rset.mp hwRset
    obtain ⟨p⟩ := hSconn.preconnected ⟨v0, Finset.mem_coe.mpr hv0S⟩
      ⟨v, Finset.mem_coe.mpr hvS⟩
    let p' : (rt.smallGraph S).Walk base
        ⟨v, Finset.mem_union.mpr (Or.inl hvS)⟩ :=
      p.map (rt.smallInclusion S)
    have hvw : (rt.smallGraph S).Adj
        ⟨v, Finset.mem_union.mpr (Or.inl hvS)⟩ w := hvr
    exact (p'.concat hvw).reachable

lemma smallGraph_isTree (S : Finset V) (hS : S.Nonempty)
    (hSconn : (rt.G.induce (S : Set V)).Connected) :
    (rt.smallGraph S).IsTree := by
  classical
  have hconn : (rt.smallGraph S).Connected := rt.smallTree_connected S hS hSconn
  have hacyc : (rt.smallGraph S).IsAcyclic := by
    let f : rt.smallGraph S →g rt.G :=
      { toFun := fun x => x.1
        map_rel' := by intro x y hxy; exact hxy }
    exact SimpleGraph.IsAcyclic.comap f Subtype.val_injective rt.isTree.isAcyclic
  exact ⟨hconn, hacyc⟩

lemma smallRoot_nonempty (S : Finset V) (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, 2 ≤ rt.dR v) :
    (rt.smallRoot S).Nonempty := by
  classical
  obtain ⟨v, hvS⟩ := hS
  have hcard : 2 ≤ (nbrsIn rt.G v rt.R).card := hdeg v hvS
  have hpos : 0 < (nbrsIn rt.G v rt.R).card := by omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  have hrv := mem_nbrsIn.mp hr
  have hvr : rt.G.Adj v r := hrv.1
  have hrR : r ∈ rt.R := hrv.2
  have hrRset : r ∈ rt.Rset S := rt.mem_Rset.mpr ⟨hrR, v, hvS, hvr⟩
  let x : rt.smallVertex S := ⟨r, Finset.mem_union.mpr (Or.inr hrRset)⟩
  refine ⟨x, ?_⟩
  rw [rt.mem_smallRoot]
  exact hrRset

lemma smallI_nonempty (S : Finset V) (hS : S.Nonempty) (hSI : S ⊆ rt.I) :
    (Finset.univ \ rt.smallRoot S).Nonempty := by
  classical
  obtain ⟨v, hvS⟩ := hS
  have hvI : v ∈ rt.I := hSI hvS
  have hvnotR : v ∉ rt.R := (rt.mem_I).mp hvI
  have hvnotRset : v ∉ rt.Rset S := by
    intro h
    exact hvnotR (rt.mem_Rset.mp h).1
  let x : rt.smallVertex S := ⟨v, Finset.mem_union.mpr (Or.inl hvS)⟩
  refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [rt.mem_smallRoot]
  exact hvnotRset

lemma card_nbrsIn_eq_card_nbrs_induce (G : SimpleGraph V) {s : Finset V} (x : ↥s) :
    (nbrsIn G x.1 s).card = (nbrs (G.induce (s : Set V)) x).card := by
  classical
  refine Finset.card_bij (fun y hy => ?_) ?_ ?_ ?_
  · exact ⟨y, by simpa using (mem_nbrsIn.mp hy).2⟩
  · intro y hy
    exact mem_nbrs.mpr (mem_nbrsIn.mp hy).1
  · intro y1 hy1 y2 hy2 h
    exact congrArg Subtype.val h
  · intro z hz
    refine ⟨z.1, ?_, ?_⟩
    · rw [mem_nbrsIn]
      refine ⟨?_, ?_⟩
      · have hz' : (G.induce (s : Set V)).Adj x z := mem_nbrs.mp hz
        exact hz'
      · exact z.2
    · ext
      rfl

lemma edgesIn_eq_ecard_induce (G : SimpleGraph V) (s : Finset V) :
    edgesIn G s = (ecard (G.induce (s : Set V)) : ℝ) := by
  classical
  have h2 : twoEdgesIn G s = 2 * ecard (G.induce (s : Set V)) := by
    rw [twoEdgesIn]
    have hsum : (∑ v ∈ s, (nbrsIn G v s).card) =
        ∑ x : ↥s, (nbrs (G.induce (s : Set V)) x).card := by
      rw [← Finset.sum_coe_sort s (fun v => (nbrsIn G v s).card)]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact card_nbrsIn_eq_card_nbrs_induce G x
    rw [hsum]
    have hsum2 : (∑ x : ↥s, (nbrs (G.induce (s : Set V)) x).card) =
        2 * ecard (G.induce (s : Set V)) := by
      simpa [deg] using sum_deg_eq_two_mul_ecard (G.induce (s : Set V))
    exact hsum2
  rw [edgesIn, h2]
  push_cast
  ring

lemma smallRoots_iff_deg_one (S : Finset V) (hdeg : ∀ v ∈ S, 2 ≤ rt.dR v)
    (x : rt.smallVertex S) :
    x ∈ rt.smallRoot S ↔ deg (rt.smallGraph S) x = 1 := by
  classical
  constructor
  · intro hx
    rw [rt.mem_smallRoot] at hx
    obtain ⟨hxR, v, hvS, hvx⟩ := rt.mem_Rset.mp hx
    have hxdeg : deg rt.G x.1 = 1 := (rt.roots_iff_deg_one x.1).mp hxR
    have hxNcard : (nbrs rt.G x.1).card = 1 := by
      simpa [deg] using hxdeg
    obtain ⟨w, hwN⟩ := Finset.card_eq_one.mp hxNcard
    have hwNmem : w ∈ nbrs rt.G x.1 := by
      rw [hwN]
      simp
    have hwadj : rt.G.Adj x.1 w := mem_nbrs.mp hwNmem
    have hvN : v ∈ nbrs rt.G x.1 := mem_nbrs.mpr hvx.symm
    have hvw : v = w := by
      rw [hwN] at hvN
      simpa using hvN
    have hwS : w ∈ S := by
      rwa [← hvw]
    have hnbrs : nbrs (rt.smallGraph S) x =
        {⟨w, Finset.mem_union.mpr (Or.inl hwS)⟩} := by
      ext y
      rw [mem_nbrs, Finset.mem_singleton]
      constructor
      · intro hy
        have hyN : y.1 ∈ nbrs rt.G x.1 := mem_nbrs.mpr hy
        rw [hwN] at hyN
        have hyw : y.1 = w := by simpa using hyN
        exact Subtype.ext hyw
      · intro hy
        rw [hy]
        exact hwadj
    change (nbrs (rt.smallGraph S) x).card = 1
    rw [hnbrs]
    simp
  · intro hdeg1
    by_contra hxnot
    have hxS : x.1 ∈ S := by
      rcases Finset.mem_union.mp x.2 with h | h
      · exact h
      · exact (hxnot (by rw [rt.mem_smallRoot]; exact h)).elim
    have hNcard : 2 ≤ (nbrsIn rt.G x.1 rt.R).card := hdeg x.1 hxS
    have hN1 : 1 < (nbrsIn rt.G x.1 rt.R).card := by omega
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp hN1
    have hr1data := mem_nbrsIn.mp hr1
    have hr2data := mem_nbrsIn.mp hr2
    have hr1R : r1 ∈ rt.R := hr1data.2
    have hr2R : r2 ∈ rt.R := hr2data.2
    have hxr1 : rt.G.Adj x.1 r1 := hr1data.1
    have hxr2 : rt.G.Adj x.1 r2 := hr2data.1
    have hr1Rset : r1 ∈ rt.Rset S := rt.mem_Rset.mpr ⟨hr1R, x.1, hxS, hxr1⟩
    have hr2Rset : r2 ∈ rt.Rset S := rt.mem_Rset.mpr ⟨hr2R, x.1, hxS, hxr2⟩
    let y1 : rt.smallVertex S := ⟨r1, Finset.mem_union.mpr (Or.inr hr1Rset)⟩
    let y2 : rt.smallVertex S := ⟨r2, Finset.mem_union.mpr (Or.inr hr2Rset)⟩
    have hy1 : y1 ∈ nbrs (rt.smallGraph S) x := by
      exact mem_nbrs.mpr hxr1
    have hy2 : y2 ∈ nbrs (rt.smallGraph S) x := by
      exact mem_nbrs.mpr hxr2
    have hyne : y1 ≠ y2 := by
      intro h
      exact hne (congrArg Subtype.val h)
    have htwo : 1 < (nbrs (rt.smallGraph S) x).card :=
      Finset.one_lt_card.mpr ⟨y1, hy1, y2, hy2, hyne⟩
    have hcard : (nbrs (rt.smallGraph S) x).card = 1 := by
      simpa [deg] using hdeg1
    omega

noncomputable def smallTree (S : Finset V) (hS : S.Nonempty) (hSI : S ⊆ rt.I)
    (hSconn : (rt.G.induce (S : Set V)).Connected)
    (hdeg : ∀ v ∈ S, 2 ≤ rt.dR v) :
    LeafRootedTree (rt.smallVertex S) where
  G := rt.smallGraph S
  isTree := rt.smallGraph_isTree S hS hSconn
  R := rt.smallRoot S
  R_nonempty := rt.smallRoot_nonempty S hS hdeg
  roots_iff_deg_one := fun x => rt.smallRoots_iff_deg_one S hdeg x
  I_nonempty := rt.smallI_nonempty S hS hSI
  colour := fun x => rt.colour x.1
  colour_proper := fun h => rt.colour_proper h

lemma smallTree_mem_I (S : Finset V) (hS : S.Nonempty) (hSI : S ⊆ rt.I)
    (hSconn : (rt.G.induce (S : Set V)).Connected)
    (hdeg : ∀ v ∈ S, 2 ≤ rt.dR v) (x : rt.smallVertex S) :
    x ∈ (rt.smallTree S hS hSI hSconn hdeg).I ↔ x.1 ∈ S := by
  classical
  change x ∈ Finset.univ \ rt.smallRoot S ↔ x.1 ∈ S
  rw [Finset.mem_sdiff, rt.mem_smallRoot]
  constructor
  · intro h
    rcases Finset.mem_union.mp x.2 with hxS | hxR
    · exact hxS
    · exact (h.2 hxR).elim
  · intro hxS
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hxRset
    have hxI : x.1 ∈ rt.I := hSI hxS
    have hxnotR : x.1 ∉ rt.R := (rt.mem_I).mp hxI
    exact hxnotR (rt.mem_Rset.mp hxRset).1

lemma smallTree_dR (S : Finset V) (hS : S.Nonempty) (hSI : S ⊆ rt.I)
    (hSconn : (rt.G.induce (S : Set V)).Connected)
    (hdeg : ∀ v ∈ S, 2 ≤ rt.dR v) (v : rt.smallVertex S) (hvS : v.1 ∈ S) :
    (rt.smallTree S hS hSI hSconn hdeg).dR v = rt.dR v.1 := by
  classical
  change (nbrsIn (rt.smallGraph S) v (rt.smallRoot S)).card =
    (nbrsIn rt.G v.1 rt.R).card
  refine Finset.card_bij (fun y hy => y.1) ?_ ?_ ?_
  · intro y hy
    have hydata := mem_nbrsIn.mp hy
    have hyRoot : y ∈ rt.smallRoot S := hydata.2
    have hyRset : y.1 ∈ rt.Rset S := (rt.mem_smallRoot.mp hyRoot)
    have hyR : y.1 ∈ rt.R := (rt.mem_Rset.mp hyRset).1
    exact mem_nbrsIn.mpr ⟨hydata.1, hyR⟩
  · intro y1 _ y2 _ h
    exact Subtype.ext h
  · intro z hz
    have hzdata := mem_nbrsIn.mp hz
    have hzadj : rt.G.Adj v.1 z := hzdata.1
    have hzR : z ∈ rt.R := hzdata.2
    have hzRset : z ∈ rt.Rset S := rt.mem_Rset.mpr ⟨hzR, v.1, hvS, hzadj⟩
    let y : rt.smallVertex S := ⟨z, Finset.mem_union.mpr (Or.inr hzRset)⟩
    refine ⟨y, ?_, rfl⟩
    rw [mem_nbrsIn]
    refine ⟨hzadj, ?_⟩
    rw [rt.mem_smallRoot]
    exact hzRset

lemma smallTree_isAdmissible (S : Finset V) (hS : S.Nonempty) (hSI : S ⊆ rt.I)
    (hSconn : (rt.G.induce (S : Set V)).Connected)
    (hdeg : ∀ v ∈ S, 2 ≤ rt.dR v) {lam : ℝ}
    (hadm : rt.IsAdmissible lam) :
    (rt.smallTree S hS hSI hSconn hdeg).IsAdmissible lam := by
  classical
  let st := rt.smallTree S hS hSI hSconn hdeg
  change st.IsAdmissible lam
  rcases hadm with ⟨hlam, hdR, heS⟩
  refine ⟨hlam, ?_, ?_⟩
  · intro v hvI
    have hvS : v.1 ∈ S := (rt.smallTree_mem_I S hS hSI hSconn hdeg v).mp hvI
    rw [rt.smallTree_dR S hS hSI hSconn hdeg v hvS]
    exact hdR v.1 (hSI hvS)
  · intro C hCI hCne hCconn
    let C0 : Finset V := C.image (fun x : rt.smallVertex S => x.1)
    have hC0S : C0 ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxC, hxy⟩
      rw [← hxy]
      exact (rt.smallTree_mem_I S hS hSI hSconn hdeg x).mp (hCI hxC)
    have hC0I : C0 ⊆ rt.I := hC0S.trans hSI
    have hC0ne : C0.Nonempty := by
      obtain ⟨x, hx⟩ := hCne
      exact ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hC0card : C0.card = C.card := by
      dsimp [C0]
      exact Finset.card_image_of_injective C Subtype.val_injective
    let f : ↥C → ↥C0 := fun x =>
      ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        have hval : x.1.1 = y.1.1 :=
          congrArg (fun z : ↥C0 => z.1) hxy
        exact Subtype.ext (Subtype.ext hval)
      · intro y
        rcases Finset.mem_image.mp y.2 with ⟨x, hxC, hxy⟩
        refine ⟨⟨x, hxC⟩, ?_⟩
        apply Subtype.ext
        exact hxy
    let e : ↥C ≃ ↥C0 := Equiv.ofBijective f hf
    let iso : (rt.smallGraph S).induce (C : Set (rt.smallVertex S)) ≃g
        rt.G.induce (C0 : Set V) :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          rfl }
    have hC0conn : (rt.G.induce (C0 : Set V)).Connected :=
      iso.connected_iff.mp hCconn
    have hedge : edgesIn st.G C = edgesIn rt.G C0 := by
      change edgesIn (rt.smallGraph S) C = edgesIn rt.G C0
      rw [edgesIn_eq_ecard_induce (rt.smallGraph S) C,
        edgesIn_eq_ecard_induce rt.G C0]
      exact_mod_cast iso.card_edgeFinset_eq
    have hsum : (∑ v ∈ C, st.dR v) = ∑ v ∈ C0, rt.dR v := by
      have h1 : (∑ v ∈ C, st.dR v) = ∑ v ∈ C, rt.dR v.1 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        exact rt.smallTree_dR S hS hSI hSconn hdeg x
          ((rt.smallTree_mem_I S hS hSI hSconn hdeg x).mp (hCI hx))
      have h2 : (∑ v ∈ C0, rt.dR v) = ∑ v ∈ C, rt.dR v.1 := by
        dsimp [C0]
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact Subtype.ext hxy
      exact h1.trans h2.symm
    have hsumR : (∑ v ∈ C, (st.dR v : ℝ)) = ∑ v ∈ C0, (rt.dR v : ℝ) := by
      exact_mod_cast hsum
    have heS_eq : st.eS C = rt.eS C0 := by
      rw [st.eS_eq C hCI, rt.eS_eq C0 hC0I, hedge, hsumR]
    have hbound := heS C0 hC0I hC0ne hC0conn
    have hcardR : (C0.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hC0card
    rw [hcardR] at hbound
    rw [← heS_eq] at hbound
    exact hbound

end LeafRootedTree

end LeafCondition
