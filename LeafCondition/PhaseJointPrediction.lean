import LeafCondition.PhaseSeparation
import LeafCondition.PhaseAcceptedStrictness
import LeafCondition.PhaseComponentAtom
import LeafCondition.PhaseFactorization
import LeafCondition.HostUniform
import Mathlib

/-! # Pending-component joint prediction bound

The component-recovery bound for a pending component `C` of `T[D]`:
the accepted mass of `{X_C = g(W)}` is `O(n^{-|C|} p^{-e_C})`.
The proof uses the outside factor, the resampling likelihood bound,
the reference kernel `Q₀`, and the ordinary-root density bound.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- A block belongs to the pending component `C` if it is a pending-root
block whose parent lies in `C`. -/
noncomputable def cBlockPred (D C : Finset V) (b : rt.BlockIndex D) : Prop :=
  match b with
  | Sum.inl _ => False
  | Sum.inr r =>
      (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ C

noncomputable instance cBlockPredDecidable (D C : Finset V) :
    DecidablePred (rt.cBlockPred D C) :=
  fun _ => Classical.dec _

abbrev CBlockFamily (D C : Finset V) :=
  (b : {b : rt.BlockIndex D // rt.cBlockPred D C b}) →
    ↥(rt.rootBlockIndex D b.1) → U

abbrev CBlockIndex (D C : Finset V) := {b : rt.BlockIndex D // rt.cBlockPred D C b}

abbrev NonCBlockFamily (D C : Finset V) :=
  (b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}) →
    ↥(rt.rootBlockIndex D b.1) → U

noncomputable def blockFamilySplit (D C : Finset V) :
    ((b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U) ≃
      rt.CBlockFamily (U := U) D C × rt.NonCBlockFamily (U := U) D C := by
  classical
  exact LeafCondition.piSplit
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
    (p := rt.cBlockPred D C)

lemma blockOf_not_cBlock_of_mem_Rset_I_minus_C
    (D C : Finset V) (r : ↥rt.R)
    (hr : r.1 ∈ rt.Rset (rt.I \ C)) :
    ¬ rt.cBlockPred D C
      (LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r) := by
  classical
  set b := LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r with hbdef
  change ¬ rt.cBlockPred D C b
  have hmem : r ∈ rt.rootBlockIndex D b :=
    by
      rw [hbdef]
      exact LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r
  cases hb : b with
  | inl J =>
      rw [hb] at hmem
      unfold cBlockPred
      simp
  | inr r0 =>
      rw [hb] at hmem
      have hr0 : r = ⟨r0.1, rt.Rset_subset_R D r0.2⟩ :=
        (rt.mem_rootBlockIndex_inr D r0 r).mp hmem
      have hpar : (rt.rootParent r).1 ∈ rt.I \ C :=
        rt.rootParent_mem_of_mem_Rset (D := rt.I \ C) hr
      have hnotC : (rt.rootParent r).1 ∉ C := (Finset.mem_sdiff.mp hpar).2
      rw [hr0] at hnotC
      unfold cBlockPred
      exact hnotC

lemma restrictRset_blockEquiv_symm_eq_of_agree_nonC
    (D C : Finset V)
    (y y' : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (h : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}, y b.1 = y' b.1) :
    rt.restrictRset (rt.I \ C)
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm y) =
      rt.restrictRset (rt.I \ C)
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm y') := by
  classical
  funext r
  let rR : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ C) r.2⟩
  have hb : ¬ rt.cBlockPred D C
      (LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rR) :=
    rt.blockOf_not_cBlock_of_mem_Rset_I_minus_C D C rR r.2
  have hy := congrFun (h ⟨LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rR, hb⟩)
    ⟨rR, LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rR⟩
  change ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm y) rR =
    ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm y') rR
  simp only [LeafCondition.blockEquiv_symm_apply]
  exact hy

lemma eventOutside_mem_iff_of_agree_nonC
    (D C : Finset V) (hDI : D ⊆ rt.I)
    (xOut : ↥(D \ C) → U)
    (wOut : ↥(rt.Rset (rt.I \ C)) → U)
    (x : ↥rt.I → U)
    (y y' : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (h : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}, y b.1 = y' b.1) :
    ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm y) ∈ rt.eventOutside D C hDI xOut wOut) ↔
      ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm y') ∈ rt.eventOutside D C hDI xOut wOut) := by
  classical
  have hrest := rt.restrictRset_blockEquiv_symm_eq_of_agree_nonC D C y y' h
  simp only [eventOutside, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hw⟩
    exact ⟨hx, by rw [← hrest]; exact hw⟩
  · rintro ⟨hx, hw⟩
    exact ⟨hx, by rw [hrest]; exact hw⟩

lemma outsideEvent_mem_iff_of_agree_nonC
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (x : ↥rt.I → U)
    (yblk yblk' : (b : rt.BlockIndex D) →
      ↥(rt.rootBlockIndex D b) → U)
    (h : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D (A.image Subtype.val) b},
      yblk b.1 = yblk' b.1) :
    ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yblk) ∈
          rt.outsideEvent D Uset hDI A y zV f xOut wOut) ↔
      ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yblk') ∈
          rt.outsideEvent D Uset hDI A y zV f xOut wOut) := by
  classical
  unfold outsideEvent
  exact rt.eventOutside_mem_iff_of_agree_nonC D (A.image Subtype.val) hDI
    (rt.xOutFull D Uset A y hDI (rt.zOfB Uset y zV) xOut)
    (rt.wOutFull A Uset f wOut) x yblk yblk' h

lemma eventS1_outsideEvent_mem_iff_of_agree_nonC
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (x : ↥rt.I → U)
    (yblk yblk' : (b : rt.BlockIndex D) →
      ↥(rt.rootBlockIndex D b) → U)
    (h : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D (A.image Subtype.val) b},
      yblk b.1 = yblk' b.1) :
    ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yblk) ∈
          rt.eventS1 y A1 x1 ∩ rt.outsideEvent D Uset hDI A y zV f xOut wOut) ↔
      ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yblk') ∈
          rt.eventS1 y A1 x1 ∩ rt.outsideEvent D Uset hDI A y zV f xOut wOut) := by
  classical
  have hout := rt.outsideEvent_mem_iff_of_agree_nonC D Uset hUset hDI A y hAD
    zV f xOut wOut x yblk yblk' h
  have hfst : ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yblk) ∈ rt.eventS1 y A1 x1) ↔
      ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yblk') ∈ rt.eventS1 y A1 x1) := by
    simp [eventS1]
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hfst.mp h1, hout.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hfst.mpr h1, hout.mpr h2⟩

noncomputable def outsidePhaseEvent
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U) :
    Finset (BlockPhase (rt := rt) U D) := by
  classical
  exact Finset.univ.filter (fun p =>
    (rt.phaseBlockEquiv U D).symm p ∈
      rt.eventS1 y A1 x1 ∩ rt.outsideEvent D Uset hDI A y zV f xOut wOut)

lemma outsidePhaseEvent_indep_nonC
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (x : ↥rt.I → U)
    (yblk yblk' : (b : rt.BlockIndex D) →
      ↥(rt.rootBlockIndex D b) → U)
    (h : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D (A.image Subtype.val) b},
      yblk b.1 = yblk' b.1) :
    ((x, yblk) ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) ↔
      ((x, yblk') ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) := by
  classical
  unfold outsidePhaseEvent
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm yblk) ∈
        rt.eventS1 y A1 x1 ∩ rt.outsideEvent D Uset hDI A y zV f xOut wOut) ↔
    ((x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm yblk') ∈
        rt.eventS1 y A1 x1 ∩ rt.outsideEvent D Uset hDI A y zV f xOut wOut)
  exact rt.eventS1_outsideEvent_mem_iff_of_agree_nonC D Uset hUset hDI A y hAD
    zV f xOut wOut A1 x1 x yblk yblk' h

noncomputable def extendOutsideX
    (B : BipartiteHost U) (hn : 0 < B.n)
    (y : ↥rt.I) (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U) :
    ↥rt.I → U :=
  fun v => if h : v ∈ (insert y A1 : Set ↥rt.I) then x1 ⟨v, h⟩ else defaultU B hn

lemma outsidePhaseEvent_xC_eq
    (B : BipartiteHost U) (hn : 0 < B.n)
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (hA1 : insert y A1 = A)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (p : BlockPhase (rt := rt) U D)
    (hp : p ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1)
    (v : ↥rt.I) (hv : v.1 ∈ A.image Subtype.val) :
    p.1 v = rt.extendOutsideX B hn y A1 x1 v := by
  classical
  unfold outsidePhaseEvent at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have he1 : (rt.phaseBlockEquiv U D).symm p ∈ rt.eventS1 y A1 x1 :=
    (Finset.mem_inter.mp hp).1
  unfold eventS1 at he1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1
  rcases Finset.mem_image.mp hv with ⟨a, ha, hav⟩
  have haA1 : a ∈ (insert y A1 : Finset ↥rt.I) := by rwa [hA1]
  have hav' : a = v := Subtype.ext hav
  have hvA1f : v ∈ (insert y A1 : Finset ↥rt.I) := by rwa [← hav']
  have hvA1 : v ∈ (insert y (A1 : Set ↥rt.I) : Set ↥rt.I) := by
    rw [Set.mem_insert_iff]
    rw [Finset.mem_insert] at hvA1f
    rcases hvA1f with hvy | hvin
    · exact Or.inl hvy
    · exact Or.inr (Finset.mem_coe.mpr hvin)
  have hval := congrFun he1 ⟨v, hvA1⟩
  have hfst : ((rt.phaseBlockEquiv U D).symm p).1 = p.1 := rfl
  rw [hfst] at hval
  have hx0 : rt.extendOutsideX B hn y A1 x1 v = x1 ⟨v, hvA1⟩ := by
    unfold extendOutsideX
    simp [hvA1]
  rw [hx0]
  simpa using hval

lemma bOf_eq_of_mem_outsidePhaseEvent
    (B : BipartiteHost U) (hn : 0 < B.n)
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I) (hA1 : insert y A1 = A)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (hyA : y ∈ A) (hyB : y.1 ∈ rt.Bset Uset) (a : U)
    (hx1 : x1 ⟨y, by simp⟩ = a)
    (p : BlockPhase (rt := rt) U D)
    (hp : p ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) :
    rt.bOf (U := U) (yI := y) hyB p.1 = a := by
  classical
  let v : ↥rt.I := ⟨y.1, rt.Bset_subset_I Uset hyB⟩
  have hvA : v.1 ∈ A.image Subtype.val :=
    Finset.mem_image.mpr ⟨y, hyA, rfl⟩
  have hxCv := rt.outsidePhaseEvent_xC_eq B hn D Uset hDI A y zV f xOut wOut A1
    hA1 x1 p hp v hvA
  have hvy : v = y := Subtype.ext rfl
  have hyA1 : y ∈ (insert y A1 : Set ↥rt.I) := by
    rw [Set.mem_insert_iff]
    exact Or.inl rfl
  have hx0y : rt.extendOutsideX B hn y A1 x1 y = x1 ⟨y, hyA1⟩ := by
    unfold extendOutsideX
    simp [hyA1]
  have helem : (⟨y, hyA1⟩ : ↥(insert y A1 : Set ↥rt.I)) = ⟨y, by simp⟩ :=
    Subtype.ext rfl
  have hx1y : x1 ⟨y, hyA1⟩ = a := by
    rw [helem]
    exact hx1
  calc
    rt.bOf (U := U) (yI := y) hyB p.1 = p.1 v := rfl
    _ = rt.extendOutsideX B hn y A1 x1 v := hxCv
    _ = rt.extendOutsideX B hn y A1 x1 y := by rw [hvy]
    _ = x1 ⟨y, hyA1⟩ := hx0y
    _ = a := hx1y

lemma outsidePhaseEvent_eq_image
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U) :
    rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 =
      (rt.eventS1 y A1 x1 ∩
        rt.outsideEvent D Uset hDI A y zV f xOut wOut).image
        (rt.phaseBlockEquiv U D) := by
  classical
  unfold outsidePhaseEvent
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hp
    refine ⟨(rt.phaseBlockEquiv U D).symm p, hp, ?_⟩
    exact (rt.phaseBlockEquiv U D).apply_symm_apply p
  · rintro ⟨a, ha, hap⟩
    rw [← hap]
    simpa using ha

lemma phaseLawBlock_outsidePhaseEvent_prob
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) =
      (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.eventS1 y A1 x1 ∩
          rt.outsideEvent D Uset hDI A y zV f xOut wOut) := by
  classical
  rw [rt.outsidePhaseEvent_eq_image]
  unfold phaseLawBlock
  rw [LeafCondition.prob_map_equiv_image]

lemma innerPhaseLaw_map_fst
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) :
    (rt.innerPhaseLaw B hpos hE D K).map Prod.fst =
      rt.innerLaw B hpos hE := by
  classical
  apply FinProb.ext
  intro x
  exact rt.phaseLaw_map_fst_mass B hpos D K (rt.innerLaw B hpos hE) x

lemma innerPhaseLaw_prob_eventS1
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (y : ↥rt.I) (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U) :
    (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventS1 y A1 x1) =
      (rt.innerLaw B hpos hE).prob
        (Finset.univ.filter (fun x : ↥rt.I → U =>
          (fun s : ↥(insert y A1 : Set ↥rt.I) => x s.1) = x1)) := by
  classical
  let SX : Finset (↥rt.I → U) :=
    Finset.univ.filter (fun x => (fun s : ↥(insert y A1 : Set ↥rt.I) => x s.1) = x1)
  have h := FinProb.prob_preimage_eq_map_prob (p := rt.innerPhaseLaw B hpos hE D K)
    (f := Prod.fst) (S := SX)
  have hset : Finset.univ.filter (fun a : rt.Sample U => Prod.fst a ∈ SX) =
      rt.eventS1 y A1 x1 := by
    ext a
    simp [SX, eventS1]
  rw [hset] at h
  rw [rt.innerPhaseLaw_map_fst B hpos hE D K] at h
  exact h

lemma mem_insert_set_iff
    (y : ↥rt.I) (A1 : Finset ↥rt.I) (s : ↥rt.I) :
    s ∈ (insert y A1 : Set ↥rt.I) ↔ s ∈ (insert y A1 : Finset ↥rt.I) := by
  classical
  rw [Set.mem_insert_iff, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Finset.mem_coe.mp h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Finset.mem_coe.mpr h)

noncomputable def insertImageEquiv
    (A : Finset ↥rt.I) (y : ↥rt.I) (A1 : Finset ↥rt.I)
    (hA1 : insert y A1 = A) :
    ↥(insert y A1 : Set ↥rt.I) ≃ ↥(A.image Subtype.val) :=
  { toFun := fun s =>
      ⟨s.1.1, by
        have hs1 : s.1 ∈ (insert y A1 : Finset ↥rt.I) :=
          (rt.mem_insert_set_iff y A1 s.1).mp s.2
        have hsA : s.1 ∈ A := by rwa [hA1] at hs1
        exact Finset.mem_image.mpr ⟨s.1, hsA, rfl⟩⟩
    invFun := fun c =>
      let hCI : A.image Subtype.val ⊆ rt.I := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
        exact a.2
      let sI : ↥rt.I := ⟨c.1, hCI c.2⟩
      have hsF : sI ∈ (insert y A1 : Finset ↥rt.I) := by
        rcases Finset.mem_image.mp c.2 with ⟨a, haA, hav⟩
        have haA1 : a ∈ (insert y A1 : Finset ↥rt.I) := by rwa [hA1]
        have hsIa : sI = a := Subtype.ext hav.symm
        rwa [hsIa]
      ⟨sI, (rt.mem_insert_set_iff y A1 sI).mpr hsF⟩
    left_inv := by
      intro s
      apply Subtype.ext
      apply Subtype.ext
      rfl
    right_inv := by
      intro c
      apply Subtype.ext
      rfl }

set_option maxHeartbeats 2000000 in
lemma innerLaw_eventS1_atom_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I) (A1 : Finset ↥rt.I)
    (hA1 : insert y A1 = A)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (hC : C ∈ rt.components (rt.I \ D)) (hCI : C ⊆ rt.I)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ) :
    (rt.innerLaw B hpos hE).prob
        (Finset.univ.filter (fun x : ↥rt.I → U =>
          (fun s : ↥(insert y A1 : Set ↥rt.I) => x s.1) = x1))
      ≤ 2 * (κ : ℝ) ^ (Fintype.card ↥C : ℝ) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card ↥C : ℝ) - 1)) := by
  classical
  let e0 := rt.insertImageEquiv A y A1 hA1
  let eC : ↥(A.image Subtype.val) ≃ ↥C :=
    { toFun := fun c => ⟨c.1, by rw [← hCimg]; exact c.2⟩
      invFun := fun c => ⟨c.1, by rw [hCimg]; exact c.2⟩
      left_inv := by
        intro c
        apply Subtype.ext
        rfl
      right_inv := by
        intro c
        apply Subtype.ext
        rfl }
  let e := e0.trans eC
  let ψ : ↥C → U := fun c => x1 (e.symm c)
  have hval : ∀ c : ↥C, (e.symm c).1 = (⟨c.1, hCI c.2⟩ : ↥rt.I) := by
    intro c
    apply Subtype.ext
    rfl
  have heq : Finset.univ.filter (fun x : ↥rt.I → U =>
        (fun s : ↥(insert y A1 : Set ↥rt.I) => x s.1) = x1) =
      Finset.univ.filter (fun x : ↥rt.I → U =>
        (fun c : ↥C => x ⟨c.1, hCI c.2⟩) = ψ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hS
      funext c
      have hs := congrFun hS (e.symm c)
      rw [hval c] at hs
      exact hs
    · intro hCx
      funext s
      have hc := congrFun hCx (e s)
      have hval_e : (⟨(e s).1, hCI (e s).2⟩ : ↥rt.I) = s.1 := by
        apply Subtype.ext
        rfl
      rw [hval_e] at hc
      change x s.1 = x1 (e.symm (e s)) at hc
      rw [e.symm_apply_apply s] at hc
      exact hc
  rw [heq]
  exact rt.innerLaw_component_atom_le B hpos hE hDI hCI hC hNr hn hκ1 ψ

/-- The product of the block distributions over the pending-root blocks
whose parent lies in `C`. -/
noncomputable def cBlockProd
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U)
    (g : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U) : ℝ := by
  classical
  exact ∏ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
    (rt.blockDist B hpos D K x b.1).mass (g b.1)

/-- The same product directly in terms of the `C`-block coordinate family. -/
noncomputable def cBlockProdFamily
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yC : rt.CBlockFamily (U := U) D C) : ℝ := by
  classical
  exact ∏ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
    (rt.blockDist B hpos D K x b.1).mass (yC b)

/-- The product of the block distributions over the blocks not in `C`. -/
noncomputable def nonCBlockProd
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U)
    (g : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U) : ℝ := by
  classical
  exact ∏ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b},
    (rt.blockDist B hpos D K x b.1).mass (g b.1)

lemma rootLaw_mass_split
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.rootLaw B hpos D K x).mass w =
      rt.cBlockProd B hpos D K C x
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w) *
      rt.nonCBlockProd B hpos D K C x
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w) := by
  classical
  rw [rt.rootLaw_mass]
  change (∏ b : rt.BlockIndex D,
      (rt.blockDist B hpos D K x b).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w) b)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := rt.cBlockPred D C)
    (f := fun b => (rt.blockDist B hpos D K x b).mass
      ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) b))]
  rfl

lemma cBlockProd_congr_x
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x x' : ↥rt.I → U)
    (g : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (hx : ∀ v : ↥rt.I, v.1 ∈ C → x v = x' v) :
    rt.cBlockProd B hpos D K C x g = rt.cBlockProd B hpos D K C x' g := by
  classical
  unfold cBlockProd
  refine Finset.prod_congr rfl ?_
  intro b _
  rcases b with ⟨b1, hb1⟩
  cases b1 with
  | inl J =>
      have hf : False := by simpa [cBlockPred] using hb1
      exact hf.elim
  | inr r =>
      have hmem : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ C := by
        simpa [cBlockPred] using hb1
      rw [rt.blockDist_inr_eq_of_agree B hpos D K r x x' (hx _ hmem)]

lemma cBlockProd_congr_g
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U)
    (g g' : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (hg : ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, g b.1 = g' b.1) :
    rt.cBlockProd B hpos D K C x g = rt.cBlockProd B hpos D K C x g' := by
  classical
  unfold cBlockProd
  refine Finset.prod_congr rfl ?_
  intro b _
  rw [hg b]

lemma nonCBlockProd_congr_x
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (hC : C ⊆ D)
    (x x' : ↥rt.I → U)
    (g : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (hx : ∀ v : ↥rt.I, v.1 ∈ rt.I \ C → x v = x' v) :
    rt.nonCBlockProd B hpos D K C x g = rt.nonCBlockProd B hpos D K C x' g := by
  classical
  unfold nonCBlockProd
  refine Finset.prod_congr rfl ?_
  intro b _
  rcases b with ⟨b1, hb1⟩
  cases b1 with
  | inl J =>
      rw [rt.blockDist_inl_eq_of_agree B hpos D K J x x' (by
        intro v
        apply hx
        have hvJ : v.1 ∈ rt.I \ D := rt.component_subset_I_sdiff J.2 v.2
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvJ).1, ?_⟩
        intro hvC
        exact (Finset.mem_sdiff.mp hvJ).2 (hC hvC))]
  | inr r =>
      have hnotC : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∉ C := by
        simpa [cBlockPred] using hb1
      rw [rt.blockDist_inr_eq_of_agree B hpos D K r x x'
        (hx (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩)
          (Finset.mem_sdiff.mpr
            ⟨(rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).2, hnotC⟩))]

lemma nonCBlockProd_congr_g
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U)
    (g g' : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (hg : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}, g b.1 = g' b.1) :
    rt.nonCBlockProd B hpos D K C x g = rt.nonCBlockProd B hpos D K C x g' := by
  classical
  unfold nonCBlockProd
  refine Finset.prod_congr rfl ?_
  intro b _
  rw [hg b]

lemma sum_blockFamily_prod_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (P : rt.BlockIndex D → Prop) [DecidablePred P]
    (x : ↥rt.I → U) :
    (∑ g : (b : {b : rt.BlockIndex D // P b}) →
        ↥(rt.rootBlockIndex D b.1) → U,
      ∏ b : {b : rt.BlockIndex D // P b},
        (rt.blockDist B hpos D K x b.1).mass (g b)) = 1 := by
  classical
  have h := Finset.prod_univ_sum
    (t := fun b : {b : rt.BlockIndex D // P b} => (Finset.univ : Finset (↥(rt.rootBlockIndex D b.1) → U)))
    (f := fun b (a : ↥(rt.rootBlockIndex D b.1) → U) =>
      (rt.blockDist B hpos D K x b.1).mass a)
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp [FinProb.sum_mass]

lemma sum_pi_prod_mass_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    (μ : ∀ i, FinProb (β i)) :
    (∑ g : ∀ i, β i, ∏ i, (μ i).mass (g i)) = 1 := by
  classical
  have h := Finset.prod_univ_sum
    (t := fun i => (Finset.univ : Finset (β i)))
    (f := fun i a => (μ i).mass a)
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp [FinProb.sum_mass]

lemma prob_eq_sum_fiber {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (S : Finset α) (f : α → β) :
    p.prob S = ∑ b : β, p.prob (S.filter (fun a => f a = b)) := by
  classical
  rw [FinProb.prob]
  simp_rw [FinProb.prob]
  rw [← Finset.sum_fiberwise (s := S) (g := f) (f := p.mass)]

lemma phaseLawBlock_mass_block
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U)
    (y : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U) :
    (rt.phaseLawBlock B hpos hE D K).mass (x, y) =
      (rt.innerLaw B hpos hE).mass x *
        ∏ b : rt.BlockIndex D,
          (rt.blockDist B hpos D K x b).mass (y b) := by
  classical
  rw [rt.phaseLawBlock_mass]
  unfold innerPhaseLaw
  rw [rt.phaseLaw_mass, rt.rootLaw_mass]
  let eB := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  have hcomp : eB (eB.symm y) = y := eB.apply_symm_apply y
  rw [hcomp]

lemma phaseLawBlock_mass_split
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U)
    (y : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U) :
    (rt.phaseLawBlock B hpos hE D K).mass (x, y) =
      (rt.innerLaw B hpos hE).mass x *
        rt.cBlockProd B hpos D K C x y *
        rt.nonCBlockProd B hpos D K C x y := by
  classical
  rw [rt.phaseLawBlock_mass_block]
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := rt.cBlockPred D C)
    (f := fun b => (rt.blockDist B hpos D K x b).mass (y b))]
  rw [mul_assoc]
  unfold cBlockProd nonCBlockProd
  rfl

lemma cBlockProd_blockFamilySplit_symm
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yC : rt.CBlockFamily D C) (yNC : rt.NonCBlockFamily D C) :
    rt.cBlockProd B hpos D K C x
        ((rt.blockFamilySplit D C).symm (yC, yNC)) =
      ∏ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
        (rt.blockDist B hpos D K x b.1).mass (yC b) := by
  classical
  unfold cBlockProd
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  change (rt.blockFamilySplit D C).symm (yC, yNC) b.1 = yC b
  unfold blockFamilySplit
  exact LeafCondition.piSplit_symm_apply_of
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
    (p := rt.cBlockPred D C) yC yNC b.1 b.2

lemma cBlockProd_blockFamilySplit_symm_eq_family
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yC : rt.CBlockFamily D C) (yNC : rt.NonCBlockFamily D C) :
    rt.cBlockProd B hpos D K C x ((rt.blockFamilySplit D C).symm (yC, yNC)) =
      rt.cBlockProdFamily B hpos D K C x yC := by
  rw [rt.cBlockProd_blockFamilySplit_symm]
  rfl

lemma nonCBlockProd_blockFamilySplit_symm
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yC : rt.CBlockFamily D C) (yNC : rt.NonCBlockFamily D C) :
    rt.nonCBlockProd B hpos D K C x
        ((rt.blockFamilySplit D C).symm (yC, yNC)) =
      ∏ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b},
        (rt.blockDist B hpos D K x b.1).mass (yNC b) := by
  classical
  unfold nonCBlockProd
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  change (rt.blockFamilySplit D C).symm (yC, yNC) b.1 = yNC b
  unfold blockFamilySplit
  exact LeafCondition.piSplit_symm_apply_not
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
    (p := rt.cBlockPred D C) yC yNC b.1 b.2

lemma cBlockProd_blockFamilySplit_indep_yNC
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yC : rt.CBlockFamily D C)
    (yNC yNC' : rt.NonCBlockFamily D C) :
    rt.cBlockProd B hpos D K C x ((rt.blockFamilySplit D C).symm (yC, yNC)) =
      rt.cBlockProd B hpos D K C x ((rt.blockFamilySplit D C).symm (yC, yNC')) := by
  classical
  apply rt.cBlockProd_congr_g
  intro b
  unfold blockFamilySplit
  rw [LeafCondition.piSplit_symm_apply_of
        (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
        (p := rt.cBlockPred D C) yC yNC b.1 b.2,
      LeafCondition.piSplit_symm_apply_of
        (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
        (p := rt.cBlockPred D C) yC yNC' b.1 b.2]

lemma nonCBlockProd_blockFamilySplit_indep_yC
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yNC : rt.NonCBlockFamily D C)
    (yC yC' : rt.CBlockFamily D C) :
    rt.nonCBlockProd B hpos D K C x ((rt.blockFamilySplit D C).symm (yC, yNC)) =
      rt.nonCBlockProd B hpos D K C x ((rt.blockFamilySplit D C).symm (yC', yNC)) := by
  classical
  apply rt.nonCBlockProd_congr_g
  intro b
  unfold blockFamilySplit
  rw [LeafCondition.piSplit_symm_apply_not
        (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
        (p := rt.cBlockPred D C) yC yNC b.1 b.2,
      LeafCondition.piSplit_symm_apply_not
        (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
        (p := rt.cBlockPred D C) yC' yNC b.1 b.2]

lemma sum_cBlockProd_blockFamilySplit_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) (yNC : rt.NonCBlockFamily D C) :
    (∑ yC : rt.CBlockFamily D C,
      rt.cBlockProd B hpos D K C x ((rt.blockFamilySplit D C).symm (yC, yNC))) = 1 := by
  classical
  have hsum := rt.sum_blockFamily_prod_eq_one B hpos D K (rt.cBlockPred D C) x
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro yC _
  exact rt.cBlockProd_blockFamilySplit_symm B hpos D K C x yC yNC

lemma sum_cBlockProdFamily_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x : ↥rt.I → U) :
    (∑ yC : rt.CBlockFamily D C,
      rt.cBlockProdFamily B hpos D K C x yC) = 1 := by
  classical
  rw [← rt.sum_blockFamily_prod_eq_one B hpos D K (rt.cBlockPred D C) x]
  rfl

lemma cBlockProdFamily_congr_x
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x x' : ↥rt.I → U) (yC : rt.CBlockFamily (U := U) D C)
    (hx : ∀ v : ↥rt.I, v.1 ∈ C → x v = x' v) :
    rt.cBlockProdFamily B hpos D K C x yC =
      rt.cBlockProdFamily B hpos D K C x' yC := by
  classical
  unfold cBlockProdFamily
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  rcases b with ⟨b1, hb1⟩
  cases b1 with
  | inl J =>
      have hf : False := by simpa [cBlockPred] using hb1
      exact hf.elim
  | inr r =>
      have hmem : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ C := by
        simpa [cBlockPred] using hb1
      rw [rt.blockDist_inr_eq_of_agree B hpos D K r x x' (hx _ hmem)]

noncomputable def selectedCBlockPred (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (b : {b : rt.BlockIndex D // rt.cBlockPred D C b}) : Prop :=
  b.1 = Sum.inr r1 ∨ b.1 = Sum.inr r2

noncomputable instance selectedCBlockPredDecidable (D C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) :
    DecidablePred (rt.selectedCBlockPred D C r1 r2) :=
  fun _ => Classical.dec _

abbrev SelectedCBlockFamily (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) :=
  (b : {b : {b : rt.BlockIndex D // rt.cBlockPred D C b} //
      rt.selectedCBlockPred D C r1 r2 b}) →
    ↥(rt.rootBlockIndex D b.1.1) → U

abbrev OtherCBlockFamily (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) :=
  (b : {b : {b : rt.BlockIndex D // rt.cBlockPred D C b} //
      ¬ rt.selectedCBlockPred D C r1 r2 b}) →
    ↥(rt.rootBlockIndex D b.1.1) → U

abbrev OtherCBlockIndex (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) :=
  {b : {b : rt.BlockIndex D // rt.cBlockPred D C b} //
    ¬ rt.selectedCBlockPred D C r1 r2 b}

noncomputable def cBlockFamilySplit (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) :
    rt.CBlockFamily (U := U) D C ≃
      rt.SelectedCBlockFamily (U := U) D C r1 r2 ×
        rt.OtherCBlockFamily (U := U) D C r1 r2 := by
  classical
  exact LeafCondition.piSplit
    (X := fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
      ↥(rt.rootBlockIndex D b.1) → U)
    (p := rt.selectedCBlockPred D C r1 r2)

noncomputable def selectedCBlockProd
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2) : ℝ := by
  classical
  exact ∏ b : {b : {b : rt.BlockIndex D // rt.cBlockPred D C b} //
      rt.selectedCBlockPred D C r1 r2 b},
    (rt.blockDist B hpos D K x b.1.1).mass (gSel b)

noncomputable def otherCBlockProd
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2) : ℝ := by
  classical
  exact ∏ b : {b : {b : rt.BlockIndex D // rt.cBlockPred D C b} //
      ¬ rt.selectedCBlockPred D C r1 r2 b},
    (rt.blockDist B hpos D K x b.1.1).mass (gOther b)

lemma otherCBlockProd_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    0 ≤ rt.otherCBlockProd B hpos D K C r1 r2 x gOther := by
  classical
  unfold otherCBlockProd
  exact Finset.prod_nonneg fun b _ =>
    (rt.blockDist B hpos D K x b.1.1).nonneg (gOther b)

noncomputable def cBlockRoot (D C : Finset V)
    (b : {b : rt.BlockIndex D // rt.cBlockPred D C b}) : ↥(rt.Rset D) := by
  rcases b with ⟨b, hb⟩
  rcases b with J | r
  · exact False.elim hb
  · exact r

lemma cBlockIndex_eq_inr (D C : Finset V)
    (b : {b : rt.BlockIndex D // rt.cBlockPred D C b}) :
    b.1 = Sum.inr (rt.cBlockRoot D C b) := by
  rcases b with ⟨b, hb⟩
  rcases b with J | r
  · exact False.elim hb
  · rfl

noncomputable def cBlockIndexEquivRset (D C : Finset V) (hCD : C ⊆ D) :
    rt.CBlockIndex D C ≃ ↥(rt.Rset C) :=
  { toFun := fun b =>
      let r := rt.cBlockRoot D C b
      let root : ↥rt.R := ⟨r.1, rt.Rset_subset_R D r.2⟩
      ⟨r.1, by
        have hb : (rt.rootParent root).1 ∈ C := by
          have h := b.2
          rw [rt.cBlockIndex_eq_inr D C b] at h
          exact h
        exact (rt.mem_Rset_iff_rootParent_mem C root).mpr hb⟩
    invFun := fun r =>
      let rD : ↥(rt.Rset D) := ⟨r.1, rt.Rset_mono hCD r.2⟩
      let root : ↥rt.R := ⟨rD.1, rt.Rset_subset_R D rD.2⟩
      ⟨Sum.inr rD, by
        change (rt.rootParent root).1 ∈ C
        exact (rt.mem_Rset_iff_rootParent_mem C root).mp r.2⟩
    left_inv := by
      intro b
      apply Subtype.ext
      rw [rt.cBlockIndex_eq_inr D C b]
    right_inv := by
      intro r
      apply Subtype.ext
      rfl }

lemma card_Rset_eq_sum_dR (C : Finset V) :
    (rt.Rset C).card = ∑ v ∈ C, rt.dR v := by
  classical
  have hdisj : ∀ v ∈ C, ∀ w ∈ C, v ≠ w →
      Disjoint (nbrsIn rt.G v rt.R) (nbrsIn rt.G w rt.R) := by
    intro v _ w _ hvw
    rw [Finset.disjoint_left]
    intro r hrV hrW
    have hrR : r ∈ rt.R := (mem_nbrsIn.mp hrV).2
    obtain ⟨n, _hnadj, hnuniq⟩ := rt.exists_unique_root_nbr hrR
    have hv_eq : v = n := hnuniq v (mem_nbrsIn.mp hrV).1.symm
    have hw_eq : w = n := hnuniq w (mem_nbrsIn.mp hrW).1.symm
    exact hvw (hv_eq.trans hw_eq.symm)
  calc
    (rt.Rset C).card = (C.biUnion (fun v => nbrsIn rt.G v rt.R)).card := rfl
    _ = ∑ v ∈ C, (nbrsIn rt.G v rt.R).card := Finset.card_biUnion hdisj
    _ = ∑ v ∈ C, rt.dR v := rfl

lemma card_CBlockIndex (D C : Finset V) (hCD : C ⊆ D) :
    Fintype.card (rt.CBlockIndex D C) = ∑ v ∈ C, rt.dR v := by
  rw [← rt.card_Rset_eq_sum_dR C]
  rw [← Fintype.card_coe (rt.Rset C)]
  exact Fintype.card_congr (rt.cBlockIndexEquivRset D C hCD)

lemma card_selectedCBlockIndex (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (hr1 : rt.cBlockPred D C (Sum.inr r1))
    (hr2 : rt.cBlockPred D C (Sum.inr r2)) (h12 : r1 ≠ r2) :
    Fintype.card {b : rt.CBlockIndex D C //
      rt.selectedCBlockPred D C r1 r2 b} = 2 := by
  classical
  let s1 : rt.CBlockIndex D C := ⟨Sum.inr r1, hr1⟩
  let s2 : rt.CBlockIndex D C := ⟨Sum.inr r2, hr2⟩
  have hs12 : s1 ≠ s2 := by
    intro h
    have hval : Sum.inr r1 = Sum.inr r2 :=
      congrArg (fun x : rt.CBlockIndex D C => x.1) h
    exact h12 (Sum.inr.inj hval)
  let e : {b : rt.CBlockIndex D C // rt.selectedCBlockPred D C r1 r2 b} ≃
      {c : rt.CBlockIndex D C // c = s1 ∨ c = s2} :=
    { toFun := fun b =>
        ⟨b.1, by
          rcases b.2 with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)⟩
      invFun := fun c =>
        ⟨c.1, by
          rcases c.2 with h | h
          · exact Or.inl (congrArg (fun x : rt.CBlockIndex D C => x.1) h)
          · exact Or.inr (congrArg (fun x : rt.CBlockIndex D C => x.1) h)⟩
      left_inv := by
        intro b
        apply Subtype.ext
        rfl
      right_inv := by
        intro c
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e]
  exact Fintype.card_subtype_eq_or_eq_of_ne hs12

lemma card_otherCBlockIndex (D C : Finset V) (hCD : C ⊆ D)
    (r1 r2 : ↥(rt.Rset D)) (hr1 : rt.cBlockPred D C (Sum.inr r1))
    (hr2 : rt.cBlockPred D C (Sum.inr r2)) (h12 : r1 ≠ r2) :
    Fintype.card (rt.OtherCBlockIndex D C r1 r2) = (∑ v ∈ C, rt.dR v) - 2 := by
  classical
  have hcompl := Fintype.card_subtype_compl (α := rt.CBlockIndex D C)
    (p := fun b : rt.CBlockIndex D C => rt.selectedCBlockPred D C r1 r2 b)
  change Fintype.card (rt.OtherCBlockIndex D C r1 r2) = (∑ v ∈ C, rt.dR v) - 2
  rw [hcompl]
  rw [rt.card_selectedCBlockIndex D C r1 r2 hr1 hr2 h12]
  rw [rt.card_CBlockIndex D C hCD]

noncomputable def cBlockValue (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (g : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (idx : rt.OtherCBlockIndex D C r1 r2) : U :=
  let r := rt.cBlockRoot D C idx.1
  let h := rt.cBlockIndex_eq_inr D C idx.1
  (h ▸ g idx) (rt.rootSingleton D r)

noncomputable def blockFunctionValue (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (idx : rt.OtherCBlockIndex D C r1 r2)
    (h : ↥(rt.rootBlockIndex D idx.1.1) → U) : U :=
  let r := rt.cBlockRoot D C idx.1
  let e := rt.cBlockIndex_eq_inr D C idx.1
  (e ▸ h) (rt.rootSingleton D r)

lemma cBlockValue_eq_blockFunctionValue (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (g : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (idx : rt.OtherCBlockIndex D C r1 r2) :
    rt.cBlockValue D C r1 r2 g idx =
      rt.blockFunctionValue D C r1 r2 idx (g idx) := rfl

noncomputable def defaultOtherBlockFamilyForF
    (B : BipartiteHost U) (hn : 0 < B.n)
    {D Uset : Finset V} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (f : ↥(rt.Rset Uset) → U) :
    (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U := by
  classical
  intro b
  by_cases hb : b = rt.oldBlockIdx hU r1 r2
  · exact hb ▸ ((rt.rootBlockFunEquiv (U := U) Uset) f)
  · exact fun _ => defaultU B hn

lemma fOf_defaultOtherBlockFamilyForF
    (B : BipartiteHost U) (hn : 0 < B.n)
    {D Uset : Finset V} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (f : ↥(rt.Rset Uset) → U) :
    rt.fOf hU r1 r2 (rt.defaultOtherBlockFamilyForF B hn hU r1 r2 f) = f := by
  classical
  unfold fOf
  have hg : rt.defaultOtherBlockFamilyForF B hn hU r1 r2 f
      (rt.oldBlockIdx hU r1 r2) = (rt.rootBlockFunEquiv (U := U) Uset) f := by
    unfold defaultOtherBlockFamilyForF
    simp
    rfl
  rw [hg]
  exact (rt.rootBlockFunEquiv (U := U) Uset).symm_apply_apply f

lemma bOf_const {Uset : Finset V} {yI : ↥rt.I} (hyB : yI.1 ∈ rt.Bset Uset) (a : U) :
    rt.bOf hyB (fun _ : ↥rt.I => a) = a := rfl

noncomputable def uniformClassMass (B : BipartiteHost U) (a : U) : ℝ :=
  (B.uniformClassLaw (B.colour a)
    ⟨a, by simp [BipartiteHost.classFinset]⟩).mass a

noncomputable def uniformClassMassAt (B : BipartiteHost U) (b : Bool) (a : U) : ℝ :=
  if B.colour a = b then 1 / ((B.classFinset b).card : ℝ) else 0

lemma uniformClassMass_eq_uniformClassMassAt (B : BipartiteHost U) (a : U) :
    uniformClassMass B a = uniformClassMassAt B (B.colour a) a := by
  unfold uniformClassMass uniformClassMassAt
  unfold BipartiteHost.uniformClassLaw
  simp

lemma sum_uniformClassMassAt_eq_one (B : BipartiteHost U) (b : Bool)
    (hb : (B.classFinset b).Nonempty) :
    ∑ a : U, uniformClassMassAt B b a = 1 := by
  classical
  have hcardpos : (0 : ℝ) < ((B.classFinset b).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hb
  have hclass : (Finset.univ.filter (fun a : U => B.colour a = b)) =
      B.classFinset b := by
    simp [BipartiteHost.classFinset]
  have h1 : (∑ a : U, uniformClassMassAt B b a) =
      ∑ a ∈ Finset.univ.filter (fun a : U => B.colour a = b),
        1 / ((B.classFinset b).card : ℝ) := by
    rw [show (∑ a : U, uniformClassMassAt B b a) =
        ∑ a : U, (if B.colour a = b then
          1 / ((B.classFinset b).card : ℝ) else 0) from rfl]
    rw [← Finset.sum_filter]
  rw [h1, hclass, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcardpos.ne']

lemma classFinset_nonempty_of_ecard (B : BipartiteHost U) (hE : 0 < ecard B.G)
    (c : Bool) : (B.classFinset c).Nonempty := by
  classical
  have hcard : 0 < B.G.edgeFinset.card := by simpa [ecard] using hE
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
  rw [SimpleGraph.mem_edgeFinset] at he
  revert he
  induction e using Sym2.ind with
  | _ x y =>
      intro he
      rw [SimpleGraph.mem_edgeSet] at he
      have hcol := B.proper he
      by_cases hx : B.colour x = c
      · exact ⟨x, by simp [BipartiteHost.classFinset, hx]⟩
      · have hy : B.colour y = c := by
          cases hx' : B.colour x <;> cases hy' : B.colour y <;> simp_all
        exact ⟨y, by simp [BipartiteHost.classFinset, hy]⟩

lemma hostStep_mass_le_uniformClass_opposite
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (a b : U) :
    (hostStep B hpos a).mass b ≤
      (κ / B.p) * uniformClassMassAt B (!B.colour a) b := by
  classical
  by_cases hcol : B.colour b = !B.colour a
  · let hne : (B.classFinset (B.colour b)).Nonempty :=
      ⟨b, by simp [BipartiteHost.classFinset]⟩
    have h1 := B.hostStep_mass_le_uniformClass hpos hNr hn a b
    have hlaw : (B.uniformClassLaw (B.colour b) hne).mass b =
        uniformClassMassAt B (!B.colour a) b := by
      rw [← hcol]
      rfl
    rw [hlaw] at h1
    exact h1
  · have hzero : (hostStep B hpos a).mass b = 0 := by
      by_contra hne
      have hposmass : 0 < (hostStep B hpos a).mass b :=
        lt_of_le_of_ne ((hostStep B hpos a).nonneg b) (Ne.symm hne)
      have hadj := hostStep_mass_pos_adj hpos hposmass
      have hc := B.proper hadj
      have hbcol : B.colour b = !B.colour a := by
        cases ha : B.colour a <;> cases hb : B.colour b <;> simp_all
      exact hcol hbcol
    have hunif : uniformClassMassAt B (!B.colour a) b = 0 := by
      unfold uniformClassMassAt
      rw [if_neg]
      exact hcol
    rw [hzero, hunif, mul_zero]

noncomputable def otherCBlockPrescribedClass
    (B : BipartiteHost U) (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U) (idx : rt.OtherCBlockIndex D C r1 r2) : Bool :=
  let r := rt.cBlockRoot D C idx.1
  !B.colour (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))

noncomputable def otherCBlockTreeClass
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (idx : rt.OtherCBlockIndex D C r1 r2) : Bool :=
  rt.colour (rt.cBlockRoot D C idx.1).1

lemma otherCBlockPrescribedClass_nonempty
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (idx : rt.OtherCBlockIndex D C r1 r2) :
    (B.classFinset (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)).Nonempty := by
  classical
  let r := rt.cBlockRoot D C idx.1
  let a : U := x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩)
  have hposa : 0 < deg B.G a := hpos a
  have hne : (nbrs B.G a).Nonempty := Finset.card_pos.mp hposa
  obtain ⟨w, hw⟩ := hne
  have hadj : B.G.Adj a w := mem_nbrs.mp hw
  have hcol : B.colour w = !B.colour a := by
    have h := B.proper hadj
    cases ha : B.colour a <;> cases hwcol : B.colour w <;> simp_all
  refine ⟨w, ?_⟩
  simp only [BipartiteHost.classFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold otherCBlockPrescribedClass
  simpa [r, a] using hcol

noncomputable def uniformCBlockProd (B : BipartiteHost U) (D C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (g : rt.OtherCBlockFamily (U := U) D C r1 r2) : ℝ :=
  ∏ idx : rt.OtherCBlockIndex D C r1 r2,
    uniformClassMass B (rt.cBlockValue D C r1 r2 g idx)

noncomputable def uniformCBlockProdPrescribed
    (B : BipartiteHost U) (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U) (g : rt.OtherCBlockFamily (U := U) D C r1 r2) : ℝ :=
  ∏ idx : rt.OtherCBlockIndex D C r1 r2,
    uniformClassMassAt B (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)
      (rt.cBlockValue D C r1 r2 g idx)

set_option maxHeartbeats 2000000 in
lemma otherCBlockProd_le_uniform
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.otherCBlockProd B hpos D K C r1 r2 x gOther ≤
      (κ / B.p) ^ (Fintype.card (rt.OtherCBlockIndex D C r1 r2)) *
        rt.uniformCBlockProd B D C r1 r2 gOther := by
  classical
  unfold otherCBlockProd uniformCBlockProd
  have hper : ∀ idx : rt.OtherCBlockIndex D C r1 r2,
      (rt.blockDist B hpos D K x idx.1.1).mass (gOther idx) ≤
        (κ / B.p) * uniformClassMass B (rt.cBlockValue D C r1 r2 gOther idx) := by
    intro idx
    rcases idx with ⟨⟨b, hb⟩, hsel⟩
    cases b with
    | inl J => exact False.elim hb
    | inr r =>
        rw [rt.blockDist_inr_mass_eq B hpos D K x r (gOther ⟨⟨Sum.inr r, hb⟩, hsel⟩)]
        have hval : rt.cBlockValue D C r1 r2 gOther ⟨⟨Sum.inr r, hb⟩, hsel⟩ =
            gOther ⟨⟨Sum.inr r, hb⟩, hsel⟩ (rt.rootSingleton D r) := by
          rfl
        rw [hval]
        exact B.hostStep_mass_le_uniformClass hpos hNr hn _ _
  calc
    ∏ idx : rt.OtherCBlockIndex D C r1 r2,
        (rt.blockDist B hpos D K x idx.1.1).mass (gOther idx)
      ≤ ∏ idx : rt.OtherCBlockIndex D C r1 r2,
          (κ / B.p) * uniformClassMass B (rt.cBlockValue D C r1 r2 gOther idx) :=
        Finset.prod_le_prod₀
          (fun idx _ => (rt.blockDist B hpos D K x idx.1.1).nonneg (gOther idx))
          (fun idx _ => hper idx)
    _ = (κ / B.p) ^ (Fintype.card (rt.OtherCBlockIndex D C r1 r2)) *
          ∏ idx : rt.OtherCBlockIndex D C r1 r2,
            uniformClassMass B (rt.cBlockValue D C r1 r2 gOther idx) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp

lemma otherCBlockProd_le_uniformPrescribed
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.otherCBlockProd B hpos D K C r1 r2 x gOther ≤
      (κ / B.p) ^ (Fintype.card (rt.OtherCBlockIndex D C r1 r2)) *
        rt.uniformCBlockProdPrescribed B D C r1 r2 x gOther := by
  classical
  unfold otherCBlockProd uniformCBlockProdPrescribed
  have hper : ∀ idx : rt.OtherCBlockIndex D C r1 r2,
      (rt.blockDist B hpos D K x idx.1.1).mass (gOther idx) ≤
        (κ / B.p) * uniformClassMassAt B
          (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)
          (rt.cBlockValue D C r1 r2 gOther idx) := by
    intro idx
    rcases idx with ⟨⟨b, hb⟩, hsel⟩
    cases b with
    | inl J => exact False.elim hb
    | inr r =>
        rw [rt.blockDist_inr_mass_eq B hpos D K x r (gOther ⟨⟨Sum.inr r, hb⟩, hsel⟩)]
        have hval : rt.cBlockValue D C r1 r2 gOther ⟨⟨Sum.inr r, hb⟩, hsel⟩ =
            gOther ⟨⟨Sum.inr r, hb⟩, hsel⟩ (rt.rootSingleton D r) := by
          rfl
        rw [hval]
        have hclass : rt.otherCBlockPrescribedClass B D C r1 r2 x
            ⟨⟨Sum.inr r, hb⟩, hsel⟩ =
            !B.colour (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩)) := by
          unfold otherCBlockPrescribedClass
          rfl
        rw [hclass]
        exact hostStep_mass_le_uniformClass_opposite B hpos hNr hn _ _
  calc
    ∏ idx : rt.OtherCBlockIndex D C r1 r2,
        (rt.blockDist B hpos D K x idx.1.1).mass (gOther idx)
      ≤ ∏ idx : rt.OtherCBlockIndex D C r1 r2,
          (κ / B.p) * uniformClassMassAt B
            (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)
            (rt.cBlockValue D C r1 r2 gOther idx) :=
        Finset.prod_le_prod₀
          (fun idx _ => (rt.blockDist B hpos D K x idx.1.1).nonneg (gOther idx))
          (fun idx _ => hper idx)
    _ = (κ / B.p) ^ (Fintype.card (rt.OtherCBlockIndex D C r1 r2)) *
          ∏ idx : rt.OtherCBlockIndex D C r1 r2,
            uniformClassMassAt B
              (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)
              (rt.cBlockValue D C r1 r2 gOther idx) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp

lemma sum_uniformClassMassAt_blockFunctionValue
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (idx : rt.OtherCBlockIndex D C r1 r2) :
    (∑ h : ↥(rt.rootBlockIndex D idx.1.1) → U,
        uniformClassMassAt B (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)
          (rt.blockFunctionValue D C r1 r2 idx h)) = 1 := by
  classical
  rcases idx with ⟨⟨b, hb⟩, hsel⟩
  cases b with
  | inl J => exact False.elim hb
  | inr r =>
      let bclass : Bool := rt.otherCBlockPrescribedClass B D C r1 r2 x
        ⟨⟨Sum.inr r, hb⟩, hsel⟩
      let e := rt.blockSingletonEquiv (U := U) D r
      let F : (↥(rt.rootBlockIndex D (Sum.inr r)) → U) → ℝ :=
        fun h => uniformClassMassAt B bclass
          (rt.blockFunctionValue D C r1 r2 ⟨⟨Sum.inr r, hb⟩, hsel⟩ h)
      have hsum := Fintype.sum_equiv e (fun a : U => F (e a)) F (fun a => rfl)
      rw [← hsum]
      have hF : ∀ a : U, F (e a) = uniformClassMassAt B bclass a := by
        intro a
        change uniformClassMassAt B bclass
          (rt.blockFunctionValue D C r1 r2 ⟨⟨Sum.inr r, hb⟩, hsel⟩
            (rt.constBlock D r a)) = uniformClassMassAt B bclass a
        rfl
      simp_rw [hF]
      exact sum_uniformClassMassAt_eq_one B bclass
        (rt.otherCBlockPrescribedClass_nonempty B hpos D C r1 r2 x
          ⟨⟨Sum.inr r, hb⟩, hsel⟩)

lemma sum_uniformCBlockProdPrescribed_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) :
    (∑ g : rt.OtherCBlockFamily (U := U) D C r1 r2,
        rt.uniformCBlockProdPrescribed B D C r1 r2 x g) = 1 := by
  classical
  unfold uniformCBlockProdPrescribed
  simp_rw [rt.cBlockValue_eq_blockFunctionValue]
  have h := Finset.prod_univ_sum
    (t := fun idx : rt.OtherCBlockIndex D C r1 r2 =>
      (Finset.univ : Finset (↥(rt.rootBlockIndex D idx.1.1) → U)))
    (f := fun idx h => uniformClassMassAt B
      (rt.otherCBlockPrescribedClass B D C r1 r2 x idx)
      (rt.blockFunctionValue D C r1 r2 idx h))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  apply Finset.prod_eq_one
  intro idx _
  exact rt.sum_uniformClassMassAt_blockFunctionValue B hpos D C r1 r2 x idx

lemma sum_uniformClassMassAt_blockFunctionValue_of_class
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (c : rt.OtherCBlockIndex D C r1 r2 → Bool)
    (hc : ∀ idx, (B.classFinset (c idx)).Nonempty)
    (idx : rt.OtherCBlockIndex D C r1 r2) :
    (∑ h : ↥(rt.rootBlockIndex D idx.1.1) → U,
        uniformClassMassAt B (c idx)
          (rt.blockFunctionValue D C r1 r2 idx h)) = 1 := by
  classical
  rcases idx with ⟨⟨b, hb⟩, hsel⟩
  cases b with
  | inl J => exact False.elim hb
  | inr r =>
      let e := rt.blockSingletonEquiv (U := U) D r
      let F : (↥(rt.rootBlockIndex D (Sum.inr r)) → U) → ℝ :=
        fun h => uniformClassMassAt B (c ⟨⟨Sum.inr r, hb⟩, hsel⟩)
          (rt.blockFunctionValue D C r1 r2 ⟨⟨Sum.inr r, hb⟩, hsel⟩ h)
      have hsum := Fintype.sum_equiv e (fun a : U => F (e a)) F (fun a => rfl)
      rw [← hsum]
      have hF : ∀ a : U, F (e a) =
          uniformClassMassAt B (c ⟨⟨Sum.inr r, hb⟩, hsel⟩) a := by
        intro a
        change uniformClassMassAt B (c ⟨⟨Sum.inr r, hb⟩, hsel⟩)
          (rt.blockFunctionValue D C r1 r2 ⟨⟨Sum.inr r, hb⟩, hsel⟩
            (rt.constBlock D r a)) =
          uniformClassMassAt B (c ⟨⟨Sum.inr r, hb⟩, hsel⟩) a
        rfl
      simp_rw [hF]
      exact sum_uniformClassMassAt_eq_one B (c ⟨⟨Sum.inr r, hb⟩, hsel⟩)
        (hc ⟨⟨Sum.inr r, hb⟩, hsel⟩)

lemma sum_uniformCBlockProd_of_class
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (c : rt.OtherCBlockIndex D C r1 r2 → Bool)
    (hc : ∀ idx, (B.classFinset (c idx)).Nonempty) :
    (∑ g : rt.OtherCBlockFamily (U := U) D C r1 r2,
        ∏ idx : rt.OtherCBlockIndex D C r1 r2,
          uniformClassMassAt B (c idx) (rt.cBlockValue D C r1 r2 g idx)) = 1 := by
  classical
  simp_rw [rt.cBlockValue_eq_blockFunctionValue]
  have h := Finset.prod_univ_sum
    (t := fun idx : rt.OtherCBlockIndex D C r1 r2 =>
      (Finset.univ : Finset (↥(rt.rootBlockIndex D idx.1.1) → U)))
    (f := fun idx h => uniformClassMassAt B (c idx)
      (rt.blockFunctionValue D C r1 r2 idx h))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  apply Finset.prod_eq_one
  intro idx _
  exact rt.sum_uniformClassMassAt_blockFunctionValue_of_class B hpos D C r1 r2 c hc idx

noncomputable def uniformCBlockProdTreeClass (B : BipartiteHost U) (D C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (g : rt.OtherCBlockFamily (U := U) D C r1 r2) : ℝ :=
  ∏ idx : rt.OtherCBlockIndex D C r1 r2,
    uniformClassMassAt B (rt.otherCBlockTreeClass D C r1 r2 idx)
      (rt.cBlockValue D C r1 r2 g idx)

lemma sum_uniformCBlockProdTreeClass_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D)) (hE : 0 < ecard B.G) :
    (∑ g : rt.OtherCBlockFamily (U := U) D C r1 r2,
        rt.uniformCBlockProdTreeClass B D C r1 r2 g) = 1 := by
  classical
  unfold uniformCBlockProdTreeClass
  exact rt.sum_uniformCBlockProd_of_class B hpos D C r1 r2
    (rt.otherCBlockTreeClass D C r1 r2)
    (fun idx => classFinset_nonempty_of_ecard B hE
      (rt.otherCBlockTreeClass D C r1 r2 idx))

lemma uniformCBlockProd_eq_treeClass_of_classPreserving
    (B : BipartiteHost U) (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (g : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (hclass : ∀ idx : rt.OtherCBlockIndex D C r1 r2,
      B.colour (rt.cBlockValue D C r1 r2 g idx) =
        rt.otherCBlockTreeClass D C r1 r2 idx) :
    rt.uniformCBlockProd B D C r1 r2 g =
      rt.uniformCBlockProdTreeClass B D C r1 r2 g := by
  classical
  unfold uniformCBlockProd uniformCBlockProdTreeClass
  apply Finset.prod_congr rfl
  intro idx _
  rw [uniformClassMass_eq_uniformClassMassAt]
  rw [hclass idx]

lemma otherCBlockPrescribedClass_eq_treeClass
    (B : BipartiteHost U) (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (hx : ∀ v : ↥rt.I, B.colour (x v) = rt.colour v.1)
    (idx : rt.OtherCBlockIndex D C r1 r2) :
    rt.otherCBlockPrescribedClass B D C r1 r2 x idx =
      rt.otherCBlockTreeClass D C r1 r2 idx := by
  classical
  let r := rt.cBlockRoot D C idx.1
  let root : ↥rt.R := ⟨r.1, rt.Rset_subset_R D r.2⟩
  have hadj : rt.G.Adj root.1 (rt.rootParent root).1 :=
    (rt.exists_unique_root_nbr root.2).choose_spec.1
  have hdiff : rt.colour root.1 ≠ rt.colour (rt.rootParent root).1 :=
    rt.colour_proper hadj
  have hparent : rt.colour (rt.rootParent root).1 = !rt.colour root.1 := by
    cases h1 : rt.colour root.1 <;>
      cases h2 : rt.colour (rt.rootParent root).1 <;> simp_all
  have hxpar := hx (rt.rootParent root)
  unfold otherCBlockPrescribedClass otherCBlockTreeClass
  dsimp only
  change Bool.not (B.colour (x (rt.rootParent root))) = rt.colour root.1
  rw [hxpar, hparent]
  simp

lemma uniformCBlockProdPrescribed_eq_treeClass
    (B : BipartiteHost U) (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U) (g : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (hx : ∀ v : ↥rt.I, B.colour (x v) = rt.colour v.1) :
    rt.uniformCBlockProdPrescribed B D C r1 r2 x g =
      rt.uniformCBlockProdTreeClass B D C r1 r2 g := by
  classical
  unfold uniformCBlockProdPrescribed uniformCBlockProdTreeClass
  apply Finset.prod_congr rfl
  intro idx _
  rw [rt.otherCBlockPrescribedClass_eq_treeClass B D C r1 r2 x hx idx]

lemma wOutBlockConditions_iff_restrictO0Root
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (w : ↥rt.R → U) (wOut : ↥(rt.O0Root A Uset) → U) :
    (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) b =
        fun r : ↥(rt.rootBlockIndex D b) =>
          wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2
            r r.2⟩)
    ↔ (∀ r : ↥(rt.O0Root A Uset),
        w ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
          (Finset.mem_sdiff.mp r.2).1⟩ = wOut r) := by
  classical
  constructor
  · intro hblock r
    let rRoot : ↥rt.R :=
      ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
        (Finset.mem_sdiff.mp r.2).1⟩
    let b0 := LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rRoot
    have hmem0 : rRoot ∈ rt.rootBlockIndex D b0 :=
      LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
    have hnotS : ¬ rt.blockInS D (rt.sepS Uset A) b0 :=
      rt.blockOf_notInS_of_mem_Rset D Uset hUset A hAD rRoot
        (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2
    let r' : ↥(rt.rootBlockIndex D b0) := ⟨rRoot, hmem0⟩
    have hcomp := congrFun (hblock ⟨b0, hnotS⟩) r'
    have hleft : w ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
          (Finset.mem_sdiff.mp r.2).1⟩ =
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w) b0 r' := by
      rw [LeafCondition.blockEquiv_apply]
    have hright :
        (fun r'' : ↥(rt.rootBlockIndex D b0) =>
          wOut ⟨r''.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b0 hnotS
            r'' r''.2⟩) r' = wOut r := by
      apply congrArg wOut
      apply Subtype.ext
      rfl
    rw [hleft, hcomp]
  · intro hpoint b
    funext r
    have hO0 : r.1.1 ∈ rt.O0Root A Uset :=
      rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 b.2 r r.2
    have hp := hpoint ⟨r.1.1, hO0⟩
    rw [LeafCondition.blockEquiv_apply]
    simpa using hp

abbrev OutsideData (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I) :=
  (↥(rt.Rset Uset) → U) ×
  (↥(rt.Bset Uset \ {y.1}) → U) ×
  (↥(rt.O0X D Uset A y) → U) ×
  (↥(rt.O0Root A Uset) → U)

noncomputable instance outsideDataDecidableEq
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I) :
    DecidableEq (rt.OutsideData (U := U) D Uset A y) :=
  Classical.decEq _

noncomputable def outsideDataOfSample
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (ω : rt.Sample U) : rt.OutsideData (U := U) D Uset A y :=
  (rt.localW Uset ω,
   rt.zOnB Uset y.1 ω.1,
   fun v => ω.1 (rt.O0XtoR D Uset A y hUset hDI v).1,
   fun r => ω.2 ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
     (Finset.mem_sdiff.mp r.2).1⟩)

lemma outsideData_fiber_eq_outsideEvent
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    Finset.univ.filter (fun ω : rt.Sample U =>
      rt.outsideDataOfSample D Uset A y hUset hDI ω = (f, zV, xOut, wOut)) =
      rt.outsideEvent D Uset hDI A y zV f xOut wOut := by
  classical
  ext ω
  unfold outsideEvent
  rw [rt.eventOutside_eq_eventWZO0 D Uset hUset A y hAD hDI hBA
    (rt.zOfB Uset y zV) f xOut wOut]
  rw [rt.zToB_zOfB Uset y zV]
  rw [rt.eventW_eq_localW D hUset f]
  unfold eventZ eventO0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro hdata
    unfold outsideDataOfSample at hdata
    simp only [Prod.mk.injEq] at hdata
    rcases hdata with ⟨hf, hz, hx, hw⟩
    exact ⟨⟨hf, hz⟩, ⟨fun v => congrFun hx v,
      (rt.wOutBlockConditions_iff_restrictO0Root D Uset hUset A hAD hDI ω.2 wOut).mpr
        (fun r => congrFun hw r)⟩⟩
  · intro hev
    rcases hev with ⟨⟨hf, hz⟩, ⟨hx, hb⟩⟩
    have hxfun : (fun v : ↥(rt.O0X D Uset A y) =>
        ω.1 (rt.O0XtoR D Uset A y hUset hDI v).1) = xOut := by
      funext v
      exact hx v
    have hwfun : (fun r : ↥(rt.O0Root A Uset) =>
        ω.2 ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
          (Finset.mem_sdiff.mp r.2).1⟩) = wOut := by
      funext r
      exact (rt.wOutBlockConditions_iff_restrictO0Root D Uset hUset A hAD hDI ω.2 wOut).mp hb r
    exact Prod.ext hf (Prod.ext hz (Prod.ext hxfun hwfun))

lemma sum_outsideEvent_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A) :
    (∑ O : rt.OutsideData (U := U) D Uset A y,
        (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.outsideEvent D Uset hDI A y O.2.1 O.1 O.2.2.1 O.2.2.2)) = 1 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let W := rt.outsideDataOfSample (U := U) D Uset A y hUset hDI
  have h := LeafCondition.prob_eq_sum_prob_fiber (p := p) (E := Finset.univ) (W := W)
  rw [p.prob_univ] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro O _
  rw [Finset.univ_inter]
  rw [rt.outsideData_fiber_eq_outsideEvent D Uset hUset A y hAD hDI hBA
    O.2.1 O.1 O.2.2.1 O.2.2.2]

noncomputable def referenceResampleWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (rdata : rt.ResampleData U Uset yI) : ℝ :=
  match rdata with
  | (none, _, _) => 0
  | (some z', a1, a2) => rt.Q0 B hpos hE D K hU uI yI f z' a1 a2

lemma sum_referenceResampleWeight_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) :
    (∑ rdata : rt.ResampleData U Uset yI,
        rt.referenceResampleWeight B hpos hE D K hU uI yI f rdata) ≤ 1 := by
  classical
  have hsum : (∑ rdata : rt.ResampleData U Uset yI,
        rt.referenceResampleWeight B hpos hE D K hU uI yI f rdata) =
      ∑ z' : ↥(rt.Bset Uset \ {yI.1}) → U,
        ∑ a1 : U, ∑ a2 : U,
          rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 := by
    unfold referenceResampleWeight
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_option]
    simp
  rw [hsum]
  change (∑ z' : ↥(rt.Bset Uset \ {yI.1}) → U,
    ∑ a1 : U, ∑ a2 : U,
      rt.condZ_W B hpos hE D K hU yI f z' *
        rt.pi B hpos hE D K hU uI yI f z' a1 *
        rt.pi B hpos hE D K hU uI yI f z' a2) ≤ 1
  exact rt.sum_Q0_le_one B hpos hE D K hU uI yI f

lemma sum_reference_measure_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (uI : ↥rt.I) (C : Finset V) (r1 r2 : ↥(rt.Rset D)) :
    (∑ O : rt.OutsideData (U := U) D Uset A y,
      ∑ rdata : rt.ResampleData U Uset yI,
        ∑ g : rt.OtherCBlockFamily (U := U) D C r1 r2,
          (rt.innerPhaseLaw B hpos hE D K).prob
            (rt.outsideEvent D Uset hDI A y O.2.1 O.1 O.2.2.1 O.2.2.2) *
            rt.referenceResampleWeight B hpos hE D K hU uI yI O.1 rdata *
            rt.uniformCBlockProdTreeClass B D C r1 r2 g) ≤ 1 := by
  classical
  let P : rt.OutsideData (U := U) D Uset A y → ℝ := fun O =>
    (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A y O.2.1 O.1 O.2.2.1 O.2.2.2)
  let Q : rt.OutsideData (U := U) D Uset A y →
      rt.ResampleData U Uset yI → ℝ :=
    fun O rdata => rt.referenceResampleWeight B hpos hE D K hU uI yI O.1 rdata
  let Uv : rt.OtherCBlockFamily (U := U) D C r1 r2 → ℝ :=
    fun g => rt.uniformCBlockProdTreeClass B D C r1 r2 g
  change (∑ O, ∑ rdata, ∑ g, P O * Q O rdata * Uv g) ≤ 1
  have hUsum : (∑ g, Uv g) = 1 :=
    rt.sum_uniformCBlockProdTreeClass_eq_one B hpos D C r1 r2 hE
  have hQsum : ∀ O, (∑ rdata, Q O rdata) ≤ 1 :=
    fun O => rt.sum_referenceResampleWeight_le_one B hpos hE D K hU uI yI O.1
  have hPsum : (∑ O, P O) = 1 :=
    rt.sum_outsideEvent_eq_one B hpos hE D K hU A y hAD hDI hBA
  calc
    (∑ O, ∑ rdata, ∑ g, P O * Q O rdata * Uv g)
      = ∑ O, P O * (∑ rdata, Q O rdata) * (∑ g, Uv g) := by
          apply Finset.sum_congr rfl
          intro O _
          calc
            (∑ rdata, ∑ g, P O * Q O rdata * Uv g)
              = ∑ rdata, (P O * Q O rdata) * (∑ g, Uv g) := by
                  apply Finset.sum_congr rfl
                  intro rdata _
                  exact (Finset.mul_sum (Finset.univ)
                    (fun g => Uv g) (P O * Q O rdata)).symm
            _ = (∑ rdata, P O * Q O rdata) * (∑ g, Uv g) := by
                  exact (Finset.sum_mul (Finset.univ)
                    (fun rdata => P O * Q O rdata) (∑ g, Uv g)).symm
            _ = (P O * (∑ rdata, Q O rdata)) * (∑ g, Uv g) := by
                  exact congrArg (fun x : ℝ => x * (∑ g, Uv g))
                    (Finset.mul_sum (Finset.univ)
                      (fun rdata => Q O rdata) (P O)).symm
    _ = ∑ O, P O * (∑ rdata, Q O rdata) := by
          apply Finset.sum_congr rfl
          intro O _
          rw [hUsum, mul_one]
    _ ≤ ∑ O, P O := by
          apply Finset.sum_le_sum
          intro O _
          have hP : 0 ≤ P O := by
            dsimp only [P]
            exact (rt.innerPhaseLaw B hpos hE D K).prob_nonneg _
          have hmul := mul_le_mul_of_nonneg_left (hQsum O) hP
          simpa using hmul
    _ = 1 := hPsum

noncomputable def otherCBlockFamilyOfExtSample
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    {Uset : Finset V} {yI : ↥rt.I}
    (s : rt.ExtSample U Uset yI) :
    rt.OtherCBlockFamily (U := U) D C r1 r2 :=
  (rt.cBlockFamilySplit D C r1 r2
    (fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2) b.1)).2

lemma not_blockInS_of_not_cBlockPred_of_ne_old
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (b : rt.BlockIndex D) (hC : ¬ rt.cBlockPred D C b)
    (hU : b ≠ Sum.inl ⟨Uset, hUset⟩) :
    ¬ rt.blockInS D (rt.sepS Uset A) b := by
  classical
  cases b with
  | inl J =>
      intro hBS
      have hJU : J.1 = Uset :=
        (rt.blockInS_sepS_old D Uset hUset A hAD J).mp hBS
      have hJ : J = ⟨Uset, hUset⟩ := Subtype.ext hJU
      exact hU (by rw [hJ])
  | inr rr =>
      intro hBS
      have hparA : rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩ ∈ A :=
        (rt.blockInS_sepS_pending D Uset hUset A rr).mp hBS
      have hparC : (rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩).1 ∈ C := by
        have himg : (rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩).1 ∈
            A.image Subtype.val :=
          Finset.mem_image.mpr
            ⟨rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩, hparA, rfl⟩
        rwa [hCimg] at himg
      exact hC hparC

lemma blockInS_of_cBlockPred
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (b : rt.BlockIndex D) (hc : rt.cBlockPred D C b) :
    rt.blockInS D (rt.sepS Uset A) b := by
  classical
  cases b with
  | inl J =>
      unfold cBlockPred at hc
      change False at hc
      exact hc.elim
  | inr rr =>
      unfold cBlockPred at hc
      change (rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩).1 ∈ C at hc
      have hparA : rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩ ∈ A := by
        have himg : (rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩).1 ∈
            A.image Subtype.val := by
          rw [hCimg]
          exact hc
        rcases Finset.mem_image.mp himg with ⟨a, haA, haeq⟩
        have ha : a = rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩ := Subtype.ext haeq
        rw [← ha]
        exact haA
      exact (rt.blockInS_sepS_pending D Uset hUset A rr).mpr hparA

noncomputable def nonCBlockFamilyFromO
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (O : rt.OutsideData (U := U) D Uset A y) :
    (b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}) →
      ↥(rt.rootBlockIndex D b.1) → U := by
  classical
  intro b
  by_cases hU : b.1 = Sum.inl ⟨Uset, hUset⟩
  · exact hU ▸ ((rt.rootBlockFunEquiv (U := U) Uset) O.1)
  · refine fun r => ?_
    have hnotS : ¬ rt.blockInS D (rt.sepS Uset A) b.1 :=
      rt.not_blockInS_of_not_cBlockPred_of_ne_old D Uset hUset A hAD C hCimg b.1 b.2 hU
    exact O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 hnotS r r.2⟩

noncomputable def otherBlockFamilyOfParam
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D))
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U := by
  classical
  intro b
  by_cases hC : rt.cBlockPred D C b.1
  · exact wRest ⟨⟨b.1, hC⟩, by
      intro hs
      rcases hs with h1 | h2
      · exact b.2.1 h1
      · exact b.2.2 h2⟩
  · exact rt.nonCBlockFamilyFromO D Uset hUset A y hAD hDI C hCimg O ⟨b.1, hC⟩

lemma nonCBlockFamilyFromO_apply_old
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (O : rt.OutsideData (U := U) D Uset A y)
    (hC : ¬ rt.cBlockPred D C (Sum.inl ⟨Uset, hUset⟩)) :
    rt.nonCBlockFamilyFromO D Uset hUset A y hAD hDI C hCimg O
      ⟨Sum.inl ⟨Uset, hUset⟩, hC⟩ =
      (rt.rootBlockFunEquiv (U := U) Uset) O.1 := by
  classical
  unfold nonCBlockFamilyFromO
  simp only [dif_pos rfl]
  rfl

lemma otherBlockFamilyOfParam_apply_of_cBlockPred
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D))
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (b : rt.OtherBlockIndex D r1 r2) (hC : rt.cBlockPred D C b.1) :
    rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest b =
      wRest ⟨⟨b.1, hC⟩, by
        intro hs
        rcases hs with h1 | h2
        · exact b.2.1 h1
        · exact b.2.2 h2⟩ := by
  classical
  unfold otherBlockFamilyOfParam
  simp [hC]

lemma otherBlockFamilyOfParam_apply_of_not_cBlockPred
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D))
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (b : rt.OtherBlockIndex D r1 r2) (hC : ¬ rt.cBlockPred D C b.1) :
    rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest b =
      rt.nonCBlockFamilyFromO D Uset hUset A y hAD hDI C hCimg O ⟨b.1, hC⟩ := by
  classical
  unfold otherBlockFamilyOfParam
  simp [hC]

lemma cBlockFamilySplit_snd_apply
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (x : rt.CBlockFamily (U := U) D C)
    (b : {b : rt.CBlockIndex D C // ¬ rt.selectedCBlockPred D C r1 r2 b}) :
    (rt.cBlockFamilySplit D C r1 r2 x).2 b = x b.1 := by
  rfl

lemma sum_selectedCBlockProd_eq_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) :
    (∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
      rt.selectedCBlockProd B hpos D K C r1 r2 x gSel) = 1 := by
  classical
  unfold selectedCBlockProd
  exact sum_pi_prod_mass_eq_one
    (ι := {b : {b : rt.BlockIndex D // rt.cBlockPred D C b} //
      rt.selectedCBlockPred D C r1 r2 b})
    (β := fun b => ↥(rt.rootBlockIndex D b.1.1) → U)
    (μ := fun b => rt.blockDist B hpos D K x b.1.1)

lemma cBlockProdFamily_split_selected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (gC : rt.CBlockFamily (U := U) D C) :
    rt.cBlockProdFamily B hpos D K C x gC =
      rt.selectedCBlockProd B hpos D K C r1 r2 x
        (rt.cBlockFamilySplit D C r1 r2 gC).1 *
      rt.otherCBlockProd B hpos D K C r1 r2 x
        (rt.cBlockFamilySplit D C r1 r2 gC).2 := by
  classical
  unfold cBlockProdFamily
  rw [← Fintype.prod_subtype_mul_prod_subtype
    (p := rt.selectedCBlockPred D C r1 r2)
    (f := fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
      (rt.blockDist B hpos D K x b.1).mass (gC b))]
  unfold selectedCBlockProd otherCBlockProd cBlockFamilySplit
  rfl

lemma cBlockCondition_eq_split
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (p : BlockPhase (rt := rt) U D)
    (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    (∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
        p.2 b.1 = (rt.cBlockFamilySplit D C r1 r2).symm (gSel, gOther) b) ↔
      ((rt.cBlockFamilySplit D C r1 r2
          (fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} => p.2 b.1)).1 = gSel ∧
        (rt.cBlockFamilySplit D C r1 r2
          (fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} => p.2 b.1)).2 = gOther) := by
  classical
  let e := rt.cBlockFamilySplit (U := U) D C r1 r2
  constructor
  · intro h
    constructor
    · funext b
      have hb := h b.1
      have hsymm : (rt.cBlockFamilySplit (U := U) D C r1 r2).symm (gSel, gOther) b.1 = gSel b := by
        unfold cBlockFamilySplit
        exact LeafCondition.piSplit_symm_apply_of
          (X := fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
            ↥(rt.rootBlockIndex D b.1) → U)
          (p := rt.selectedCBlockPred D C r1 r2) gSel gOther b.1 b.2
      rw [hsymm] at hb
      change p.2 b.1.1 = gSel b
      exact hb
    · funext b
      have hb := h b.1
      have hsymm : (rt.cBlockFamilySplit (U := U) D C r1 r2).symm (gSel, gOther) b.1 = gOther b := by
        unfold cBlockFamilySplit
        exact LeafCondition.piSplit_symm_apply_not
          (X := fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
            ↥(rt.rootBlockIndex D b.1) → U)
          (p := rt.selectedCBlockPred D C r1 r2) gSel gOther b.1 b.2
      rw [hsymm] at hb
      change p.2 b.1.1 = gOther b
      exact hb
  · intro h b
    by_cases hs : rt.selectedCBlockPred D C r1 r2 b
    · have hb := congrFun h.1 ⟨b, hs⟩
      have hval : (e (fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} => p.2 b.1)).1 ⟨b, hs⟩ =
          p.2 b.1 := by
        rfl
      rw [hval] at hb
      have hsymm : (rt.cBlockFamilySplit (U := U) D C r1 r2).symm (gSel, gOther) b = gSel ⟨b, hs⟩ := by
        unfold cBlockFamilySplit
        exact LeafCondition.piSplit_symm_apply_of
          (X := fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
            ↥(rt.rootBlockIndex D b.1) → U)
          (p := rt.selectedCBlockPred D C r1 r2) gSel gOther b hs
      rw [hsymm]
      exact hb
    · have hb := congrFun h.2 ⟨b, hs⟩
      have hval : (e (fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} => p.2 b.1)).2 ⟨b, hs⟩ =
          p.2 b.1 := by
        rfl
      rw [hval] at hb
      have hsymm : (rt.cBlockFamilySplit (U := U) D C r1 r2).symm (gSel, gOther) b = gOther ⟨b, hs⟩ := by
        unfold cBlockFamilySplit
        exact LeafCondition.piSplit_symm_apply_not
          (X := fun b : {b : rt.BlockIndex D // rt.cBlockPred D C b} =>
            ↥(rt.rootBlockIndex D b.1) → U)
          (p := rt.selectedCBlockPred D C r1 r2) gSel gOther b hs
      rw [hsymm]
      exact hb

noncomputable def cPartOf (D C : Finset V) (p : BlockPhase (rt := rt) U D) :
    rt.CBlockFamily (U := U) D C :=
  fun b => p.2 b.1

noncomputable def cBlockCond
    (gC : rt.CBlockFamily (U := U) D C) : Finset (BlockPhase (rt := rt) U D) := by
  exact Finset.univ.filter (fun p =>
    ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b)

noncomputable def selectedCBlockCond
    (r1 r2 : ↥(rt.Rset D))
    (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2) :
    Finset (BlockPhase (rt := rt) U D) := by
  classical
  exact Finset.univ.filter (fun p =>
    (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).1 = gSel)

noncomputable def otherCBlockCond
    (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    Finset (BlockPhase (rt := rt) U D) := by
  classical
  exact Finset.univ.filter (fun p =>
    (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).2 = gOther)

lemma mem_cBlockCond_iff
    (D C : Finset V) (gC : rt.CBlockFamily (U := U) D C)
    (p : BlockPhase (rt := rt) U D) :
    p ∈ rt.cBlockCond (U := U) gC ↔
      ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b := by
  classical
  simp [cBlockCond]

lemma mem_otherCBlockCond_iff
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (p : BlockPhase (rt := rt) U D) :
    p ∈ rt.otherCBlockCond (U := U) r1 r2 gOther ↔
      (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).2 = gOther := by
  classical
  simp [otherCBlockCond]

lemma mem_selectedCBlockCond_iff
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2)
    (p : BlockPhase (rt := rt) U D) :
    p ∈ rt.selectedCBlockCond (U := U) r1 r2 gSel ↔
      (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).1 = gSel := by
  classical
  simp [selectedCBlockCond]

lemma selected_filter_other_eq_cBlockCond
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    (E : Finset (BlockPhase (rt := rt) U D))
    (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    (E ∩ rt.otherCBlockCond (U := U) r1 r2 gOther).filter
        (fun p =>
          (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).1 = gSel)
      = E ∩ Finset.univ.filter (fun p =>
          ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
            p.2 b.1 = (rt.cBlockFamilySplit (U := U) D C r1 r2).symm (gSel, gOther) b) := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and,
    rt.mem_otherCBlockCond_iff]
  constructor
  · rintro ⟨⟨hE, hOther⟩, hSel⟩
    refine ⟨hE, ?_⟩
    exact (rt.cBlockCondition_eq_split D C r1 r2 p gSel gOther).mpr ⟨hSel, hOther⟩
  · rintro ⟨hE, hFull⟩
    have h := (rt.cBlockCondition_eq_split D C r1 r2 p gSel gOther).mp hFull
    exact ⟨⟨hE, h.2⟩, h.1⟩

set_option maxHeartbeats 80000000 in
lemma phaseLawBlock_prob_cBlock_fixed
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (x0 : ↥rt.I → U)
    (E : Finset (BlockPhase (rt := rt) U D))
    (hInv : ∀ (x : ↥rt.I → U)
      (y y' : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U),
      (∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}, y b.1 = y' b.1) →
      ((x, y) ∈ E ↔ (x, y') ∈ E))
    (hxC : ∀ p ∈ E, ∀ v : ↥rt.I, v.1 ∈ C → p.1 v = x0 v)
    (gC : rt.CBlockFamily (U := U) D C) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (E ∩ Finset.univ.filter (fun p =>
          ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b))
      = (rt.phaseLawBlock B hpos hE D K).prob E *
        rt.cBlockProdFamily B hpos D K C x0 gC := by
  classical
  let P := rt.phaseLawBlock B hpos hE D K
  let eY := rt.blockFamilySplit (U := U) D C
  let ep : BlockPhase (rt := rt) U D ≃
      (↥rt.I → U) ×
        (rt.CBlockFamily (U := U) D C × rt.NonCBlockFamily (U := U) D C) :=
    Equiv.prodCongr (Equiv.refl (↥rt.I → U)) eY
  let R0 : ℝ := rt.cBlockProdFamily B hpos D K C x0 gC
  have hmass (x : ↥rt.I → U) (yC : rt.CBlockFamily (U := U) D C)
      (yNC : rt.NonCBlockFamily (U := U) D C) :
      P.mass (x, eY.symm (yC, yNC)) =
        (rt.innerLaw B hpos hE).mass x *
          rt.cBlockProdFamily B hpos D K C x yC *
          rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC)) := by
    change (rt.phaseLawBlock B hpos hE D K).mass (x, eY.symm (yC, yNC)) = _
    rw [rt.phaseLawBlock_mass_split]
    rw [rt.cBlockProd_blockFamilySplit_symm_eq_family]
  have hEvent_indep (x : ↥rt.I → U) (yC yC' : rt.CBlockFamily (U := U) D C)
      (yNC : rt.NonCBlockFamily (U := U) D C) :
      ((x, eY.symm (yC, yNC)) ∈ E) ↔ ((x, eY.symm (yC', yNC)) ∈ E) := by
    have hagree : ∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b},
        eY.symm (yC, yNC) b.1 = eY.symm (yC', yNC) b.1 := by
      intro b
      change (rt.blockFamilySplit D C).symm (yC, yNC) b.1 =
        (rt.blockFamilySplit D C).symm (yC', yNC) b.1
      unfold blockFamilySplit
      rw [LeafCondition.piSplit_symm_apply_not
            (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
            (p := rt.cBlockPred D C) yC yNC b.1 b.2,
          LeafCondition.piSplit_symm_apply_not
            (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
            (p := rt.cBlockPred D C) yC' yNC b.1 b.2]
    have h := hInv x (eY.symm (yC, yNC)) (eY.symm (yC', yNC))
    apply h
    exact hagree
  have hNC_indep (x : ↥rt.I → U) (yC yC' : rt.CBlockFamily (U := U) D C)
      (yNC : rt.NonCBlockFamily (U := U) D C) :
      rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC)) =
        rt.nonCBlockProd B hpos D K C x (eY.symm (yC', yNC)) := by
    simpa [eY] using rt.nonCBlockProd_blockFamilySplit_indep_yC B hpos D K C x yNC yC yC'
  have hCond_iff (yC : rt.CBlockFamily (U := U) D C)
      (yNC : rt.NonCBlockFamily (U := U) D C) :
      (∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
        eY.symm (yC, yNC) b.1 = gC b) ↔ yC = gC := by
    constructor
    · intro h
      funext b
      have hb := h b
      have h1 : eY.symm (yC, yNC) b.1 = yC b := by
        unfold eY blockFamilySplit
        exact LeafCondition.piSplit_symm_apply_of
          (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
          (p := rt.cBlockPred D C) yC yNC b.1 b.2
      rwa [h1] at hb
    · intro h b
      rw [h]
      unfold eY blockFamilySplit
      exact LeafCondition.piSplit_symm_apply_of
        (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → U)
        (p := rt.cBlockPred D C) gC yNC b.1 b.2
  have hprob_ind (S : Finset (BlockPhase (rt := rt) U D)) :
      P.prob S = ∑ p, if p ∈ S then P.mass p else 0 := by
    rw [FinProb.prob]
    rw [← Finset.sum_filter]
    simp
  have hreindex (f : BlockPhase (rt := rt) U D → ℝ) :
      (∑ p, f p) = ∑ q, f (ep.symm q) := by
    exact Fintype.sum_equiv ep f (fun q => f (ep.symm q)) (fun p => by simp)
  have hprob_expand (S : Finset (BlockPhase (rt := rt) U D)) :
      P.prob S = ∑ x : ↥rt.I → U,
        ∑ yC : rt.CBlockFamily (U := U) D C,
          ∑ yNC : rt.NonCBlockFamily (U := U) D C,
            if (x, eY.symm (yC, yNC)) ∈ S then
              (rt.innerLaw B hpos hE).mass x *
                rt.cBlockProdFamily B hpos D K C x yC *
                rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC))
            else 0 := by
    rw [hprob_ind S, hreindex, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro yC _
    apply Finset.sum_congr rfl
    intro yNC _
    change (if (x, eY.symm (yC, yNC)) ∈ S then
        P.mass (x, eY.symm (yC, yNC)) else 0) = _
    rw [hmass x yC yNC]
  have hCeq (x : ↥rt.I → U) (yNC : rt.NonCBlockFamily (U := U) D C)
      (he : (x, eY.symm (gC, yNC)) ∈ E) :
      rt.cBlockProdFamily B hpos D K C x gC =
        rt.cBlockProdFamily B hpos D K C x0 gC := by
    apply rt.cBlockProdFamily_congr_x B hpos D K C x x0 gC
    intro v hv
    exact hxC (x, eY.symm (gC, yNC)) he v hv
  have hfull' : P.prob E =
      ∑ x : ↥rt.I → U,
        ∑ yNC : rt.NonCBlockFamily (U := U) D C,
          if (x, eY.symm (gC, yNC)) ∈ E then
            (rt.innerLaw B hpos hE).mass x *
              rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
          else 0 := by
    rw [hprob_expand E]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro yNC _
    calc
      (∑ yC : rt.CBlockFamily (U := U) D C,
          if (x, eY.symm (yC, yNC)) ∈ E then
            (rt.innerLaw B hpos hE).mass x *
              rt.cBlockProdFamily B hpos D K C x yC *
              rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC))
          else 0)
          = ∑ yC : rt.CBlockFamily (U := U) D C,
              if (x, eY.symm (gC, yNC)) ∈ E then
                (rt.innerLaw B hpos hE).mass x *
                  rt.cBlockProdFamily B hpos D K C x yC *
                  rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
              else 0 := by
            apply Finset.sum_congr rfl
            intro yC _
            by_cases he : (x, eY.symm (yC, yNC)) ∈ E
            · have he' : (x, eY.symm (gC, yNC)) ∈ E :=
                (hEvent_indep x yC gC yNC).mp he
              rw [if_pos he, if_pos he', hNC_indep x yC gC yNC]
            · have he' : (x, eY.symm (gC, yNC)) ∉ E := by
                intro hg
                exact he ((hEvent_indep x yC gC yNC).mpr hg)
              rw [if_neg he, if_neg he']
      _ = (if (x, eY.symm (gC, yNC)) ∈ E then
              (rt.innerLaw B hpos hE).mass x *
                rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
            else 0) *
            (∑ yC : rt.CBlockFamily (U := U) D C,
              rt.cBlockProdFamily B hpos D K C x yC) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro yC _
            split_ifs <;> ring
      _ = (if (x, eY.symm (gC, yNC)) ∈ E then
              (rt.innerLaw B hpos hE).mass x *
                rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
            else 0) := by
            rw [rt.sum_cBlockProdFamily_eq_one, mul_one]
  have hjoint_eq : P.prob
      (E ∩ Finset.univ.filter (fun p =>
        ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b))
      = R0 * P.prob E := by
    rw [hprob_expand (E ∩ Finset.univ.filter (fun p =>
        ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b))]
    -- simplify the filter membership
    have hfilter : ∀ (x : ↥rt.I → U) (yC : rt.CBlockFamily (U := U) D C)
        (yNC : rt.NonCBlockFamily (U := U) D C),
        ((x, eY.symm (yC, yNC)) ∈ E ∩ Finset.univ.filter (fun p =>
          ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b)) ↔
        ((x, eY.symm (yC, yNC)) ∈ E ∧ yC = gC) := by
      intro x yC yNC
      rw [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨hE, hmemuniv, hcond⟩
        exact ⟨hE, (hCond_iff yC yNC).mp hcond⟩
      · rintro ⟨hE, hyC⟩
        exact ⟨hE, Finset.mem_univ _, (hCond_iff yC yNC).mpr hyC⟩
    -- convert to the yC=gC sum
    have hstep : (∑ x : ↥rt.I → U,
        ∑ yC : rt.CBlockFamily (U := U) D C,
          ∑ yNC : rt.NonCBlockFamily (U := U) D C,
            if (x, eY.symm (yC, yNC)) ∈ E ∩
                Finset.univ.filter (fun p =>
                  ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b) then
              (rt.innerLaw B hpos hE).mass x *
                rt.cBlockProdFamily B hpos D K C x yC *
                rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC))
            else 0)
        = ∑ x : ↥rt.I → U,
            ∑ yNC : rt.NonCBlockFamily (U := U) D C,
              if (x, eY.symm (gC, yNC)) ∈ E then
                (rt.innerLaw B hpos hE).mass x *
                  rt.cBlockProdFamily B hpos D K C x gC *
                  rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
              else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro yNC _
      calc
        (∑ yC : rt.CBlockFamily (U := U) D C,
            if (x, eY.symm (yC, yNC)) ∈ E ∩
                Finset.univ.filter (fun p =>
                  ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b) then
              (rt.innerLaw B hpos hE).mass x *
                rt.cBlockProdFamily B hpos D K C x yC *
                rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC))
            else 0)
            = ∑ yC : rt.CBlockFamily (U := U) D C,
                if (x, eY.symm (yC, yNC)) ∈ E ∧ yC = gC then
                  (rt.innerLaw B hpos hE).mass x *
                    rt.cBlockProdFamily B hpos D K C x yC *
                    rt.nonCBlockProd B hpos D K C x (eY.symm (yC, yNC))
                else 0 := by
              apply Finset.sum_congr rfl
              intro yC _
              by_cases hc : (x, eY.symm (yC, yNC)) ∈ E ∧ yC = gC
              · have hc' : (x, eY.symm (yC, yNC)) ∈ E ∩
                    Finset.univ.filter (fun p =>
                      ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b) :=
                  (hfilter x yC yNC).mpr hc
                rw [if_pos hc', if_pos hc]
              · have hc' : (x, eY.symm (yC, yNC)) ∉ E ∩
                    Finset.univ.filter (fun p =>
                      ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b}, p.2 b.1 = gC b) := by
                  intro hh
                  exact hc ((hfilter x yC yNC).mp hh)
                rw [if_neg hc', if_neg hc]
        _ = if (x, eY.symm (gC, yNC)) ∈ E then
              (rt.innerLaw B hpos hE).mass x *
                rt.cBlockProdFamily B hpos D K C x gC *
                rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
            else 0 := by
              rw [Finset.sum_eq_single gC]
              · by_cases he : (x, eY.symm (gC, yNC)) ∈ E
                · rw [if_pos (by simp [he]), if_pos he]
                · rw [if_neg (by simp [he]), if_neg he]
              · intro yC _ hyC
                simp [hyC]
              · intro hnot
                simp at hnot
    rw [hstep]
    -- replace the C-block product by R0 on the event and factor R0
    calc
      (∑ x : ↥rt.I → U,
          ∑ yNC : rt.NonCBlockFamily (U := U) D C,
            if (x, eY.symm (gC, yNC)) ∈ E then
              (rt.innerLaw B hpos hE).mass x *
                rt.cBlockProdFamily B hpos D K C x gC *
                rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
            else 0)
          = ∑ x : ↥rt.I → U,
              ∑ yNC : rt.NonCBlockFamily (U := U) D C,
                if (x, eY.symm (gC, yNC)) ∈ E then
                  R0 * ((rt.innerLaw B hpos hE).mass x *
                    rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC)))
                else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro yNC _
            by_cases he : (x, eY.symm (gC, yNC)) ∈ E
            · rw [if_pos he, if_pos he, hCeq x yNC he]
              ring
            · rw [if_neg he, if_neg he]
      _ = R0 * ∑ x : ↥rt.I → U,
              ∑ yNC : rt.NonCBlockFamily (U := U) D C,
                if (x, eY.symm (gC, yNC)) ∈ E then
                  (rt.innerLaw B hpos hE).mass x *
                    rt.nonCBlockProd B hpos D K C x (eY.symm (gC, yNC))
                else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro yNC _
            split_ifs <;> ring
      _ = R0 * P.prob E := by rw [hfull']
  rw [hjoint_eq, mul_comm]

set_option maxHeartbeats 80000000 in
lemma phaseLawBlock_prob_otherCBlock_fixed
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) (C : Finset V)
    (r1 r2 : ↥(rt.Rset D))
    (x0 : ↥rt.I → U)
    (E : Finset (BlockPhase (rt := rt) U D))
    (hInv : ∀ (x : ↥rt.I → U)
      (y y' : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U),
      (∀ b : {b : rt.BlockIndex D // ¬ rt.cBlockPred D C b}, y b.1 = y' b.1) →
      ((x, y) ∈ E ↔ (x, y') ∈ E))
    (hxC : ∀ p ∈ E, ∀ v : ↥rt.I, v.1 ∈ C → p.1 v = x0 v)
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (E ∩ rt.otherCBlockCond (U := U) r1 r2 gOther)
      = (rt.phaseLawBlock B hpos hE D K).prob E *
        rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther := by
  classical
  let P := rt.phaseLawBlock B hpos hE D K
  let e := rt.cBlockFamilySplit (U := U) D C r1 r2
  let Eo := E ∩ rt.otherCBlockCond (U := U) r1 r2 gOther
  have hpart : P.prob Eo =
      ∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
        P.prob (Eo.filter (fun p => (e (rt.cPartOf D C p)).1 = gSel)) := by
    exact prob_eq_sum_fiber P Eo (fun p => (e (rt.cPartOf D C p)).1)
  have hterm (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2) :
      P.prob (Eo.filter (fun p => (e (rt.cPartOf D C p)).1 = gSel))
        = P.prob (E ∩ Finset.univ.filter (fun p =>
            ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
              p.2 b.1 = e.symm (gSel, gOther) b)) := by
    have h := rt.selected_filter_other_eq_cBlockCond D C r1 r2 E gSel gOther
    simpa [e, Eo] using congrArg P.prob h
  have hsum : P.prob Eo =
      ∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
        P.prob (E ∩ Finset.univ.filter (fun p =>
          ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
            p.2 b.1 = e.symm (gSel, gOther) b)) := by
    rw [hpart]
    apply Finset.sum_congr rfl
    intro gSel _
    exact hterm gSel
  have hfull (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2) :
      P.prob (E ∩ Finset.univ.filter (fun p =>
          ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
            p.2 b.1 = e.symm (gSel, gOther) b))
        = P.prob E *
          rt.cBlockProdFamily B hpos D K C x0 (e.symm (gSel, gOther)) := by
    simpa [P] using
      rt.phaseLawBlock_prob_cBlock_fixed B hpos hE D K C x0 E hInv hxC
        (e.symm (gSel, gOther))
  have hsplit (gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2) :
      rt.cBlockProdFamily B hpos D K C x0 (e.symm (gSel, gOther))
        = rt.selectedCBlockProd B hpos D K C r1 r2 x0 gSel *
          rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther := by
    simpa [e] using
      rt.cBlockProdFamily_split_selected B hpos D K C r1 r2 x0 (e.symm (gSel, gOther))
  calc
    P.prob Eo =
        ∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
          P.prob (E ∩ Finset.univ.filter (fun p =>
            ∀ b : {b : rt.BlockIndex D // rt.cBlockPred D C b},
              p.2 b.1 = e.symm (gSel, gOther) b)) := hsum
    _ = ∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
          P.prob E *
            rt.cBlockProdFamily B hpos D K C x0 (e.symm (gSel, gOther)) := by
          apply Finset.sum_congr rfl
          intro gSel _
          rw [hfull gSel]
    _ = ∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
          P.prob E *
            (rt.selectedCBlockProd B hpos D K C r1 r2 x0 gSel *
              rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther) := by
          apply Finset.sum_congr rfl
          intro gSel _
          rw [hsplit gSel]
    _ = P.prob E * rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther := by
          calc
            (∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
                P.prob E *
                  (rt.selectedCBlockProd B hpos D K C r1 r2 x0 gSel *
                    rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther))
                = ∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
                    P.prob E * rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther *
                      rt.selectedCBlockProd B hpos D K C r1 r2 x0 gSel := by
                  apply Finset.sum_congr rfl
                  intro gSel _
                  ring
            _ = (P.prob E * rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther) *
                  (∑ gSel : rt.SelectedCBlockFamily (U := U) D C r1 r2,
                    rt.selectedCBlockProd B hpos D K C r1 r2 x0 gSel) := by
                  rw [Finset.mul_sum]
            _ = P.prob E * rt.otherCBlockProd B hpos D K C r1 r2 x0 gOther := by
                  rw [rt.sum_selectedCBlockProd_eq_one, mul_one]

noncomputable def otherBlockFamilyOfRoot
    (D : Finset V) (r1 r2 : ↥(rt.Rset D)) (w : ↥rt.R → U) :
    (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U :=
  fun b =>
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w) b.1

noncomputable instance otherBlockFamilyDecidableEq
    (D : Finset V) (r1 r2 : ↥(rt.Rset D)) :
    DecidableEq ((b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :=
  Classical.decEq _

lemma rootLaw_map_otherBlocks_eq_otherBlockLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.otherBlockFamilyOfRoot (U := U) D r1 r2)
      = rt.otherBlockLaw B hpos D K x r1 r2 := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  have hcomp : rt.otherBlockFamilyOfRoot (U := U) D r1 r2 =
      (fun y : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U =>
        fun b : rt.OtherBlockIndex D r1 r2 => y b.1) ∘ e := by
    funext w
    rfl
  rw [hcomp, ← FinProb.map_map, rt.rootLaw_map_blockEquiv]
  simpa [otherBlockLaw] using
    (LeafCondition.pi_map_pred (p := rt.blockDist B hpos D K x)
      (P := fun b : rt.BlockIndex D => b ≠ Sum.inr r1 ∧ b ≠ Sum.inr r2)
      (g := id))

set_option maxHeartbeats 1000000 in
lemma extendedKernelLaw_map_otherBlocks
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) =
      rt.otherBlockLaw B hpos D K x r1 r2 := by
  classical
  change (FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2)
      (fun g => FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g))).map
      (fun s : rt.ExtSample U Uset yI =>
        rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) =
      rt.otherBlockLaw B hpos D K x r1 r2
  rw [FinProb.map_bind]
  have hker : ∀ g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U,
      ((rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
        (fun rdata => rt.assemble hU r1 r2 x g rdata)).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) =
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map (fun _ => g) := by
    intro g
    rw [FinProb.map_map]
    have hcomp : (fun s : rt.ExtSample U Uset yI =>
          rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∘
        (fun rdata => rt.assemble hU r1 r2 x g rdata) = fun _ => g := by
      funext rdata
      change rt.otherBlockFamilyOfRoot (U := U) D r1 r2
        (rt.assemble hU r1 r2 x g rdata).1.2 = g
      unfold otherBlockFamilyOfRoot assemble
      simp only [Equiv.apply_symm_apply]
      funext b
      simp only [dif_neg b.2.1, dif_neg b.2.2]
    rw [hcomp]
  simp_rw [hker]
  rw [FinProb.bind_map_const (p := rt.otherBlockLaw B hpos D K x r1 r2)
    (K := fun g => rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU
      uI yI huU hyB r1 r2 hn x g) (h := fun g => g)]
  exact FinProb.map_id _

set_option maxHeartbeats 2000000 in
lemma extendedKernelLaw_map_otherBlocks_pair
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2)) =
      (rt.otherBlockLaw B hpos D K x r1 r2).map (fun g => (x, g)) := by
  classical
  let q := rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn x
  let r := rt.otherBlockLaw B hpos D K x r1 r2
  let other : rt.ExtSample U Uset yI →
      (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U :=
    fun s => rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2
  change q.map (fun s => (s.1.1, other s)) = r.map (fun g => (x, g))
  apply FinProb.ext
  intro p
  rcases p with ⟨a, g⟩
  rw [FinProb.map_apply, FinProb.map_apply]
  by_cases ha : a = x
  · subst a
    calc
      (∑ s : rt.ExtSample U Uset yI,
          if (s.1.1, other s) = (x, g) then q.mass s else 0)
          = ∑ s : rt.ExtSample U Uset yI,
              if other s = g then q.mass s else 0 := by
            apply Finset.sum_congr rfl
            intro s _
            by_cases hs : s.1.1 = x
            · simp [hs]
            · have hz : q.mass s = 0 := by
                simpa [q] using
                  rt.extendedKernelLaw_mass_eq_zero_of_X_ne B hpos hE D hDI K h δ τ
                    c0 hphase hU uI yI huU hyB r1 r2 hn x s hs
              simp [hs, hz]
      _ = (q.map other).mass g := by rw [FinProb.map_apply]
      _ = r.mass g := by
            have hmap : q.map other = r := by
              simpa [q, r, other] using
                rt.extendedKernelLaw_map_otherBlocks B hpos hE D hDI K h δ τ c0
                  hphase hU uI yI huU hyB r1 r2 hn x
            rw [hmap]
      _ = (r.map (fun g' => (x, g'))).mass (x, g) := by
            rw [FinProb.map_apply]
            simp
  · have hL : (∑ s : rt.ExtSample U Uset yI,
        if (s.1.1, other s) = (a, g) then q.mass s else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases hp : (s.1.1, other s) = (a, g)
      · have hsa : s.1.1 = a := congrArg Prod.fst hp
        have hsx : s.1.1 ≠ x := by
          intro h
          exact ha (hsa.symm.trans h)
        have hz : q.mass s = 0 := by
          simpa [q] using
            rt.extendedKernelLaw_mass_eq_zero_of_X_ne B hpos hE D hDI K h δ τ
              c0 hphase hU uI yI huU hyB r1 r2 hn x s hsx
        simp [hp, hz]
      · simp [hp]
    have hR : (∑ g' : (b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U,
        if (x, g') = (a, g) then r.mass g' else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro g' _
      have hxa : x ≠ a := fun h => ha h.symm
      simp [Prod.ext_iff, hxa]
    rw [hL, hR]

set_option maxHeartbeats 2000000 in
lemma extendedLaw_map_otherBlocks_eq_innerPhaseLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2)) =
      (rt.innerPhaseLaw B hpos hE D K).map
        (fun ω : rt.Sample U =>
          (ω.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 ω.2)) := by
  classical
  let otherRoot : (↥rt.R → U) →
      (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U :=
    fun w => rt.otherBlockFamilyOfRoot (U := U) D r1 r2 w
  change (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn).map (fun s : rt.ExtSample U Uset yI => (s.1.1, otherRoot s.1.2)) =
    (rt.innerPhaseLaw B hpos hE D K).map
      (fun ω : rt.Sample U => (ω.1, otherRoot ω.2))
  rw [rt.extendedLaw_eq_bind_extendedKernelLaw]
  rw [FinProb.map_bind]
  have hK (x : ↥rt.I → U) :
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x).map
          (fun s : rt.ExtSample U Uset yI => (s.1.1, otherRoot s.1.2)) =
        (rt.otherBlockLaw B hpos D K x r1 r2).map (fun g => (x, g)) := by
    simpa [otherRoot] using
      rt.extendedKernelLaw_map_otherBlocks_pair B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn x
  simp_rw [hK]
  unfold innerPhaseLaw phaseLaw
  rw [FinProb.map_bind]
  apply FinProb.bind_congr
  intro x
  have hker : ((rt.rootLaw B hpos D K x).map (fun w => (x, w))).map
        (fun ω : rt.Sample U => (ω.1, otherRoot ω.2)) =
      (rt.otherBlockLaw B hpos D K x r1 r2).map (fun g => (x, g)) := by
    rw [FinProb.map_map]
    have hcomp : (fun ω : rt.Sample U => (ω.1, otherRoot ω.2)) ∘
        (fun w : ↥rt.R → U => (x, w)) = fun w => (x, otherRoot w) := by
      funext w
      rfl
    rw [hcomp]
    have hR := rt.rootLaw_map_otherBlocks_eq_otherBlockLaw B hpos D K r1 r2 x
    rw [← hR]
    rw [FinProb.map_map]
    rfl
  exact hker.symm

noncomputable def projOther (D : Finset V) (r1 r2 : ↥(rt.Rset D))
    (p : BlockPhase (rt := rt) U D) :
    (↥rt.I → U) × ((b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :=
  (p.1, fun b => p.2 b.1)

lemma phaseLawBlock_map_projOther
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (r1 r2 : ↥(rt.Rset D)) :
    (rt.phaseLawBlock B hpos hE D K).map (rt.projOther (U := U) D r1 r2) =
      (rt.innerPhaseLaw B hpos hE D K).map
        (fun ω : rt.Sample U =>
          (ω.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 ω.2)) := by
  classical
  unfold phaseLawBlock
  rw [FinProb.map_map]
  congr 1

lemma extendedLaw_map_otherBlocks_eq_phaseLawBlock_marginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2)) =
      (rt.phaseLawBlock B hpos hE D K).map (rt.projOther (U := U) D r1 r2) := by
  rw [rt.phaseLawBlock_map_projOther B hpos hE D K r1 r2]
  exact rt.extendedLaw_map_otherBlocks_eq_innerPhaseLaw B hpos hE D hDI K h δ τ
    c0 hphase hU uI yI huU hyB r1 r2 hn

noncomputable def rootBlockRoot (D : Finset V) (r : ↥(rt.Rset D)) :
    ↥(rt.rootBlockIndex D (Sum.inr r)) :=
  ⟨⟨r.1, rt.Rset_subset_R D r.2⟩,
    (rt.mem_rootBlockIndex_inr D r ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl⟩

noncomputable def rootBlockValue (D : Finset V) (r : ↥(rt.Rset D))
    (y : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U) : U :=
  y (Sum.inr r) (rt.rootBlockRoot D r)

lemma rootBlockValue_assemble_r1
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.rootBlockValue D r1
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) (rt.assemble hU r1 r2 x g rdata).1.2) =
      rdata.2.1 := by
  classical
  unfold rootBlockValue assemble
  rw [Equiv.apply_symm_apply]
  rw [dif_pos rfl]

lemma rootBlockValue_assemble_r2
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (h12 : r1 ≠ r2) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.rootBlockValue D r2
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) (rt.assemble hU r1 r2 x g rdata).1.2) =
      rdata.2.2 := by
  classical
  unfold rootBlockValue assemble
  rw [Equiv.apply_symm_apply]
  have hne : (Sum.inr r2 : rt.BlockIndex D) ≠ (Sum.inr r1 : rt.BlockIndex D) := by
    intro h
    exact h12 (Sum.inr.inj h).symm
  rw [dif_neg hne]
  rw [dif_pos rfl]

lemma otherBlockFamilyOfRoot_assemble
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.otherBlockFamilyOfRoot (U := U) D r1 r2
        (rt.assemble hU r1 r2 x g rdata).1.2 = g := by
  classical
  funext b
  unfold otherBlockFamilyOfRoot assemble
  rw [Equiv.apply_symm_apply]
  simp only [dif_neg b.2.1, dif_neg b.2.2]

noncomputable def selectedDataOfExtSample
    {Uset : Finset V} {yI : ↥rt.I} (D : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (s : rt.ExtSample U Uset yI) :
    rt.ResampleData U Uset yI :=
  (s.2,
    rt.rootBlockValue D r1
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2),
    rt.rootBlockValue D r2
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2))

lemma selectedDataOfExtSample_assemble
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2
        (rt.assemble hU r1 r2 x g rdata) = rdata := by
  classical
  unfold selectedDataOfExtSample
  simp [rt.rootBlockValue_assemble_r1, rt.rootBlockValue_assemble_r2 hU r1 r2 h12]
  change (rdata.1, rdata.2) = rdata
  rfl

noncomputable def recordParamOfExtSample
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (C : Finset V) (r1 r2 : ↥(rt.Rset D))
    {yI : ↥rt.I}
    (s : rt.ExtSample U Uset yI) :
    rt.OutsideData (U := U) D Uset A y ×
      rt.ResampleData U Uset yI ×
      rt.OtherCBlockFamily (U := U) D C r1 r2 :=
  (rt.outsideDataOfSample (U := U) D Uset A y hUset hDI s.1,
   rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s,
   rt.otherCBlockFamilyOfExtSample D C r1 r2 s)

noncomputable def fullBlockFamilyOfParam
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (O : rt.OutsideData (U := U) D Uset A y)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U := by
  classical
  intro b
  by_cases h1 : b = Sum.inr r1
  · exact h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1)
  · by_cases h2 : b = Sum.inr r2
    · exact h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2)
    · exact rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest
        ⟨b, h1, h2⟩

noncomputable def rootRecordOfParam
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (O : rt.OutsideData (U := U) D Uset A y)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    ↥rt.R → U :=
  (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)).symm
    (rt.fullBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest)

lemma otherBlockFamilyOfRoot_eq_param
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (O : rt.OutsideData (U := U) D Uset A y)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hparam : rt.recordParamOfExtSample (U := U) D Uset A y hUset hDI C r1 r2 s =
      (O, rdata, wRest)) :
    rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2 =
      rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest := by
  classical
  unfold recordParamOfExtSample at hparam
  simp only [Prod.mk.injEq] at hparam
  rcases hparam with ⟨hO, _hrd, hw⟩
  funext b
  rcases b with ⟨b, hb⟩
  funext r
  by_cases hC : rt.cBlockPred D C b
  · rw [rt.otherBlockFamilyOfParam_apply_of_cBlockPred D Uset hUset A y hAD hDI C hCimg
      r1 r2 O wRest ⟨b, hb⟩ hC]
    let idx : {b : rt.CBlockIndex D C // ¬ rt.selectedCBlockPred D C r1 r2 b} :=
      ⟨⟨b, hC⟩, by
        intro hs
        rcases hs with h1 | h2
        · exact hb.1 h1
        · exact hb.2 h2⟩
    have hwAt : (rt.otherCBlockFamilyOfExtSample D C r1 r2 s) idx = wRest idx :=
      congrFun hw idx
    have hleft : (rt.otherCBlockFamilyOfExtSample D C r1 r2 s) idx =
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) s.1.2) b := by
      unfold otherCBlockFamilyOfExtSample
      rw [rt.cBlockFamilySplit_snd_apply]
    rw [hleft] at hwAt
    dsimp only [otherBlockFamilyOfRoot]
    rw [LeafCondition.blockEquiv_apply]
    have hAt := congrFun hwAt r
    rw [LeafCondition.blockEquiv_apply] at hAt
    change s.1.2 r.1 = wRest idx r
    exact hAt
  · rw [rt.otherBlockFamilyOfParam_apply_of_not_cBlockPred D Uset hUset A y hAD hDI C hCimg
      r1 r2 O wRest ⟨b, hb⟩ hC]
    by_cases hU : b = Sum.inl ⟨Uset, hUset⟩
    · subst hU
      have hRHS : (rt.nonCBlockFamilyFromO D Uset hUset A y hAD hDI C hCimg O
          ⟨Sum.inl ⟨Uset, hUset⟩, hC⟩) r =
          (rt.rootBlockFunEquiv (U := U) Uset) O.1 r := by
        unfold nonCBlockFamilyFromO
        simp
      rw [hRHS]
      have hOf : rt.restrictW s.1.2 Uset = O.1 := by
        have hf := congrArg Prod.fst hO
        unfold outsideDataOfSample at hf
        unfold localW at hf
        exact hf
      have hblock := rt.blockEquiv_inl_eq_rootBlockFunEquiv_restrictW D hUset s.1.2
      dsimp only [otherBlockFamilyOfRoot]
      rw [hblock, hOf]
    · have hnotS := rt.not_blockInS_of_not_cBlockPred_of_ne_old D Uset hUset A hAD C hCimg
        b hC hU
      have hRHS : (rt.nonCBlockFamilyFromO D Uset hUset A y hAD hDI C hCimg O
          ⟨b, hC⟩) r =
          O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b hnotS r r.2⟩ := by
        unfold nonCBlockFamilyFromO
        simp only [dif_neg hU]
      rw [hRHS]
      dsimp only [otherBlockFamilyOfRoot]
      rw [LeafCondition.blockEquiv_apply]
      have hOw : (fun r : ↥(rt.O0Root A Uset) =>
          s.1.2 ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
            (Finset.mem_sdiff.mp r.2).1⟩) = O.2.2.2 := by
        have := congrArg (fun x => x.2.2.2) hO
        unfold outsideDataOfSample at this
        exact this
      have hcong := congrFun hOw
        ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b hnotS r r.2⟩
      have hsub : (⟨r.1.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
          (Finset.mem_sdiff.mp (rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b hnotS r r.2)).1⟩ :
          ↥rt.R) = r.1 := Subtype.ext rfl
      rw [hsub] at hcong
      simpa using hcong

lemma localW_eq_of_otherBlockFamily_eq_param
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hother : rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2 =
      rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest) :
    rt.localW Uset s.1 = O.1 := by
  classical
  let bU : rt.BlockIndex D := Sum.inl ⟨Uset, hUset⟩
  have hb1 : bU ≠ Sum.inr r1 := by simp [bU]
  have hb2 : bU ≠ Sum.inr r2 := by simp [bU]
  let idx : rt.OtherBlockIndex D r1 r2 := ⟨bU, hb1, hb2⟩
  have hC : ¬ rt.cBlockPred D C bU := by
    dsimp only [bU]
    unfold cBlockPred
    simp
  have hval := congrFun hother idx
  rw [rt.otherBlockFamilyOfParam_apply_of_not_cBlockPred D Uset hUset A y hAD hDI C hCimg
    r1 r2 O wRest idx hC] at hval
  dsimp only [otherBlockFamilyOfRoot] at hval
  rw [rt.nonCBlockFamilyFromO_apply_old D Uset hUset A y hAD hDI C hCimg O hC] at hval
  have hloc : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) s.1.2) bU =
      (rt.rootBlockFunEquiv (U := U) Uset) (rt.localW Uset s.1) := by
    dsimp only [bU]
    exact rt.blockEquiv_inl_eq_rootBlockFunEquiv_localW D hUset s.1
  rw [hloc] at hval
  exact (rt.rootBlockFunEquiv (U := U) Uset).injective hval

lemma blockConditions_of_otherBlockFamily_eq_param
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (hr1 : rt.cBlockPred D C (Sum.inr r1)) (hr2 : rt.cBlockPred D C (Sum.inr r2))
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hother : rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2 =
      rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest) :
    ∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2) b.1 =
        fun r : ↥(rt.rootBlockIndex D b.1) =>
          O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 b.2
            r r.2⟩ := by
  classical
  intro b
  have hbS := b.2
  have hC : ¬ rt.cBlockPred D C b.1 := by
    intro hc
    cases hb : b.1 with
    | inl J =>
        rw [hb] at hc
        unfold cBlockPred at hc
        exact hc
    | inr rr =>
        rw [hb] at hc
        unfold cBlockPred at hc
        have hparA : rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩ ∈ A := by
          have himg : (rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩).1 ∈
              A.image Subtype.val := by
            rw [hCimg]
            exact hc
          rcases Finset.mem_image.mp himg with ⟨a, haA, haeq⟩
          have ha : a = rt.rootParent ⟨rr.1, rt.Rset_subset_R D rr.2⟩ := Subtype.ext haeq
          rw [← ha]
          exact haA
        have hBS : rt.blockInS D (rt.sepS Uset A) b.1 := by
          rw [hb]
          exact (rt.blockInS_sepS_pending D Uset hUset A rr).mpr hparA
        exact hbS hBS
  have hnot1 : b.1 ≠ Sum.inr r1 := by
    intro h1
    apply hC
    rw [h1]
    exact hr1
  have hnot2 : b.1 ≠ Sum.inr r2 := by
    intro h2
    apply hC
    rw [h2]
    exact hr2
  let idx : rt.OtherBlockIndex D r1 r2 := ⟨b.1, hnot1, hnot2⟩
  have hval := congrFun hother idx
  rw [rt.otherBlockFamilyOfParam_apply_of_not_cBlockPred D Uset hUset A y hAD hDI C hCimg
    r1 r2 O wRest idx hC] at hval
  dsimp only [otherBlockFamilyOfRoot] at hval
  have hU : b.1 ≠ Sum.inl ⟨Uset, hUset⟩ := by
    intro hU
    have hBS : rt.blockInS D (rt.sepS Uset A) b.1 := by
      rw [hU]
      exact (rt.blockInS_sepS_old D Uset hUset A hAD ⟨Uset, hUset⟩).mpr rfl
    exact hbS hBS
  have hfun : rt.nonCBlockFamilyFromO D Uset hUset A y hAD hDI C hCimg O ⟨b.1, hC⟩ =
      fun r : ↥(rt.rootBlockIndex D b.1) =>
        O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 hbS r r.2⟩ := by
    funext r
    unfold nonCBlockFamilyFromO
    simp only [dif_neg hU]
  rw [hval, hfun]

lemma wOut_eq_of_otherBlockFamily_eq_param
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (hr1 : rt.cBlockPred D C (Sum.inr r1)) (hr2 : rt.cBlockPred D C (Sum.inr r2))
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hother : rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2 =
      rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest) :
    (fun r : ↥(rt.O0Root A Uset) =>
      s.1.2 ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
        (Finset.mem_sdiff.mp r.2).1⟩) = O.2.2.2 := by
  have hpoint := (rt.wOutBlockConditions_iff_restrictO0Root D Uset hUset A hAD hDI
    s.1.2 O.2.2.2).mp
    (rt.blockConditions_of_otherBlockFamily_eq_param D Uset hUset A y hAD hDI C hCimg
      r1 r2 hr1 hr2 O wRest s hother)
  funext r
  exact hpoint r

lemma otherCBlockFamily_eq_of_otherBlockFamily_eq_param
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (O : rt.OutsideData (U := U) D Uset A y)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hother : rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2 =
      rt.otherBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O wRest) :
    rt.otherCBlockFamilyOfExtSample (U := U) D C r1 r2 s = wRest := by
  classical
  funext idx
  let b : rt.BlockIndex D := idx.1.1
  have hb1 : b ≠ Sum.inr r1 := fun h => idx.2 (Or.inl h)
  have hb2 : b ≠ Sum.inr r2 := fun h => idx.2 (Or.inr h)
  let oidx : rt.OtherBlockIndex D r1 r2 := ⟨b, hb1, hb2⟩
  have hval := congrFun hother oidx
  rw [rt.otherBlockFamilyOfParam_apply_of_cBlockPred D Uset hUset A y hAD hDI C hCimg
    r1 r2 O wRest oidx idx.1.2] at hval
  dsimp only [otherBlockFamilyOfRoot] at hval
  change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) s.1.2) b = wRest idx at hval
  have hL : (rt.otherCBlockFamilyOfExtSample (U := U) D C r1 r2 s) idx =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2) b := by
    unfold otherCBlockFamilyOfExtSample
    rw [rt.cBlockFamilySplit_snd_apply]
  rw [hL]
  exact hval

lemma rootRecordOfParam_eq_of_param
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I} (h12 : r1 ≠ r2)
    (O : rt.OutsideData (U := U) D Uset A y)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hparam : rt.recordParamOfExtSample (U := U) D Uset A y hUset hDI C r1 r2 s =
      (O, rdata, wRest)) :
    rt.rootRecordOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest = s.1.2 := by
  classical
  have hparam0 := hparam
  unfold recordParamOfExtSample at hparam
  simp only [Prod.mk.injEq] at hparam
  rcases hparam with ⟨hO, hrd, hw⟩
  apply (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)).injective
  rw [show (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D))
      (rt.rootRecordOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest) =
      rt.fullBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest from by
    unfold rootRecordOfParam
    exact Equiv.apply_symm_apply _ _]
  funext b
  by_cases h1 : b = Sum.inr r1
  · subst h1
    funext r
    have hL : rt.fullBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest
        (Sum.inr r1) r = rdata.2.1 := by
      unfold fullBlockFamilyOfParam
      simp only [dif_pos rfl]
      rfl
    rw [hL]
    have hwroot : r.1 = (rt.rootBlockRoot D r1).1 :=
      (rt.mem_rootBlockIndex_inr D r1 r.1).mp r.2
    rw [LeafCondition.blockEquiv_apply]
    change rdata.2.1 = s.1.2 r.1
    rw [hwroot]
    have hval : s.1.2 (rt.rootBlockRoot D r1).1 = rdata.2.1 := by
      have h := congrArg (fun x => x.2.1) hrd
      unfold selectedDataOfExtSample at h
      unfold rootBlockValue at h
      simpa using h
    exact hval.symm
  · by_cases h2 : b = Sum.inr r2
    · subst h2
      funext r
      have hL : rt.fullBlockFamilyOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest
          (Sum.inr r2) r = rdata.2.2 := by
        unfold fullBlockFamilyOfParam
        simp only [dif_neg h1, dif_pos rfl]
        rfl
      rw [hL]
      have hwroot : r.1 = (rt.rootBlockRoot D r2).1 :=
        (rt.mem_rootBlockIndex_inr D r2 r.1).mp r.2
      rw [LeafCondition.blockEquiv_apply]
      change rdata.2.2 = s.1.2 r.1
      rw [hwroot]
      have hval : s.1.2 (rt.rootBlockRoot D r2).1 = rdata.2.2 := by
        have h := congrArg (fun x => x.2.2) hrd
        unfold selectedDataOfExtSample at h
        unfold rootBlockValue at h
        simpa using h
      exact hval.symm
    · have hR := congrFun
        (rt.otherBlockFamilyOfRoot_eq_param (U := U) D Uset hUset A y hAD hDI C hCimg
          r1 r2 O rdata wRest s hparam0) ⟨b, h1, h2⟩
      unfold fullBlockFamilyOfParam
      simp only [dif_neg h1, dif_neg h2]
      exact hR.symm

noncomputable def candidateOfParam
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥C → U))
    (O : rt.OutsideData (U := U) D Uset A y)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2) :
    ↥(insert yI A1 : Set ↥rt.I) → U :=
  fun v => g (rt.rootRecordOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest)
    ⟨v.1.1, by
      have hA1Set : (insert yI A1 : Set ↥rt.I) = (A : Set ↥rt.I) := by
        simpa [Finset.coe_insert] using
          congrArg (fun s : Finset ↥rt.I => (s : Set ↥rt.I)) hA1
      have hv : v.1 ∈ (A : Set ↥rt.I) := hA1Set ▸ v.2
      have hvA : v.1 ∈ A := Finset.mem_coe.mp hv
      have hvC : v.1.1 ∈ A.image Subtype.val :=
        Finset.mem_image.mpr ⟨v.1, hvA, rfl⟩
      rwa [hCimg] at hvC⟩

noncomputable def candidateYOfParam
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI : ↥rt.I}
    (g : (↥rt.R → U) → (↥C → U))
    (O : rt.OutsideData (U := U) D Uset A y)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (hyA : yI ∈ A) : U :=
  g (rt.rootRecordOfParam D Uset hUset A y hAD hDI C hCimg r1 r2 O rdata wRest)
    ⟨yI.1, by
      have hvC : yI.1 ∈ A.image Subtype.val :=
        Finset.mem_image.mpr ⟨yI, hyA, rfl⟩
      rwa [hCimg] at hvC⟩

lemma candidateOfParam_y_eq
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D)) {yI' : ↥rt.I}
    (A1 : Finset ↥rt.I) (hA1 : insert yI' A1 = A)
    (g : (↥rt.R → U) → (↥C → U))
    (O : rt.OutsideData (U := U) D Uset A yI)
    (rdata : rt.ResampleData U Uset yI')
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (hyA : yI' ∈ A) :
    rt.candidateOfParam D Uset hUset A yI hAD hDI C hCimg r1 r2 A1 hA1 g O rdata wRest
      ⟨yI', by simp⟩ = rt.candidateYOfParam D Uset hUset A yI hAD hDI C hCimg
        r1 r2 g O rdata wRest hyA := by
  rfl

lemma xAssignEvent_implies_eventS1
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C) (hCI : C ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥C → U))
    (O : rt.OutsideData (U := U) D Uset A yI)
    (rdata : rt.ResampleData U Uset yI)
    (r1 r2 : ↥(rt.Rset D))
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hW : rt.rootRecordOfParam D Uset hUset A yI hAD hDI C hCimg r1 r2 O rdata wRest = s.1.2)
    (hx : s.1 ∈ LeafCondition.xAssignEvent rt C hCI g) :
    s.1 ∈ rt.eventS1 yI A1
      (rt.candidateOfParam D Uset hUset A yI hAD hDI C hCimg r1 r2 A1 hA1
        g O rdata wRest) := by
  classical
  unfold eventS1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  funext v
  have hvA : v.1 ∈ A := by
    have hA1Set : (insert yI A1 : Set ↥rt.I) = (A : Set ↥rt.I) := by
      simpa [Finset.coe_insert] using
        congrArg (fun s : Finset ↥rt.I => (s : Set ↥rt.I)) hA1
    exact Finset.mem_coe.mp (hA1Set ▸ v.2)
  have hvC : v.1.1 ∈ C := by
    have himg : v.1.1 ∈ A.image Subtype.val :=
      Finset.mem_image.mpr ⟨v.1, hvA, rfl⟩
    rwa [hCimg] at himg
  have hx' : (fun d : ↥C => s.1.1 ⟨d.1, hCI d.2⟩) = g s.1.2 := by
    have h := hx
    unfold LeafCondition.xAssignEvent at h
    simpa using h
  have hxv := congrFun hx' ⟨v.1.1, hvC⟩
  have hvI : (⟨v.1.1, hCI hvC⟩ : ↥rt.I) = v.1 := Subtype.ext rfl
  rw [hvI] at hxv
  rw [← hW] at hxv
  change s.1.1 v.1 = g (rt.rootRecordOfParam D Uset hUset A yI hAD hDI C hCimg
    r1 r2 O rdata wRest) ⟨v.1.1, hvC⟩
  exact hxv

lemma eventS1_implies_xAssignEvent
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (r1 r2 : ↥(rt.Rset D))
    (O : rt.OutsideData (U := U) D Uset A yI)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (s : rt.ExtSample U Uset yI) (p : BlockPhase (rt := rt) U D)
    (hW : rt.rootRecordOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
      rfl r1 r2 O rdata wRest = s.1.2)
    (hp_x : p.1 = s.1.1)
    (hS1 : (rt.phaseBlockEquiv (U := U) D).symm p ∈ rt.eventS1 yI A1
      (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
        rfl r1 r2 A1 hA1 g O rdata wRest)) :
    s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g := by
  classical
  have hS1' := hS1
  unfold eventS1 at hS1'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1'
  have hphase1 : ((rt.phaseBlockEquiv (U := U) D).symm p).1 = s.1.1 := by
    change p.1 = s.1.1
    exact hp_x
  have hseq : (fun v : ↥(insert yI A1 : Set ↥rt.I) => s.1.1 v.1) =
      rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
        rfl r1 r2 A1 hA1 g O rdata wRest := by
    simpa [hphase1] using hS1'
  unfold LeafCondition.xAssignEvent
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  funext d
  let vI : ↥rt.I := ⟨d.1, hCI d.2⟩
  have hvIA : vI ∈ A := by
    rcases Finset.mem_image.mp d.2 with ⟨a, haA, haeq⟩
    have ha : a = vI := Subtype.ext haeq
    exact ha ▸ haA
  have hA1Set : (insert yI A1 : Set ↥rt.I) = (A : Set ↥rt.I) := by
    simpa [Finset.coe_insert] using
      congrArg (fun s : Finset ↥rt.I => (s : Set ↥rt.I)) hA1
  let v : ↥(insert yI A1 : Set ↥rt.I) :=
    ⟨vI, by
      rw [hA1Set]
      exact Finset.mem_coe.mpr hvIA⟩
  have hv := congrFun hseq v
  rw [← hW]
  change s.1.1 vI = g (rt.rootRecordOfParam D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 O rdata wRest) d
  change s.1.1 v.1 = g (rt.rootRecordOfParam D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 O rdata wRest) d
  rw [hv]
  rfl

abbrev ParamCube (D Uset : Finset V) (A : Finset ↥rt.I) (yI : ↥rt.I)
    (r1 r2 : ↥(rt.Rset D)) :=
  rt.OutsideData (U := U) D Uset A yI ×
    rt.ResampleData U Uset yI ×
    rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2

noncomputable def GoodCore
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U)) (hyA : yI ∈ A)
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2) : Prop :=
  match P.2.1.1 with
  | none => False
  | some z' =>
      let a : U := rt.candidateYOfParam D Uset hUset A yI hAD hDI
        (A.image Subtype.val) rfl r1 r2 g P.1 P.2.1 P.2.2 hyA
      P.1.2.1 ∈ rt.Gamma B hpos hE D K h hUset yI hyB τ P.1.1 a ∧
      rt.theta B hpos hE D K hUset yI P.1.1 P.1.2.1 a ≤
        rt.theta B hpos hE D K hUset yI P.1.1 z' a ∧
      ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hUset yI P.1.1 a ∧
      ∀ idx : rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2,
        B.colour (rt.cBlockValue D (A.image Subtype.val) r1 r2 P.2.2 idx) =
          rt.otherCBlockTreeClass D (A.image Subtype.val) r1 r2 idx

noncomputable def GoodRef
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U)) (hyA : yI ∈ A)
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2) : Prop :=
  match P.2.1.1 with
  | none => False
  | some z' =>
      let a : U := rt.candidateYOfParam D Uset hUset A yI hAD hDI
        (A.image Subtype.val) rfl r1 r2 g P.1 P.2.1 P.2.2 hyA
      0 < (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.outsideEvent D Uset hDI A yI P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2) ∧
      z' ∈ rt.Gamma B hpos hE D K h hUset yI hyB τ P.1.1 a

noncomputable instance goodCoreDecidable
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U)) (hyA : yI ∈ A) :
    DecidablePred (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA) :=
  fun _ => Classical.dec _

lemma phaseEvent_Gamma_of_mem
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ : ℝ)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (hτ : 0 < τ)
    (ω : rt.Sample U) (hω : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hW : rt.localW Uset ω = f)
    (hB : rt.localB Uset ω = rt.boundaryRecord Uset yI b z) :
    z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b := by
  classical
  have hω' := hω
  unfold phaseEvent at hω'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω'
  obtain ⟨hinj, hmean⟩ := hω'
  have hmeanU := hmean Uset hU
  rw [hW, hB] at hmeanU
  have hposE := rt.localEvent_pos_of_phaseMean_ge B hpos hE D K h ⟨Uset, hU⟩ f
    (rt.boundaryRecord Uset yI b z) hτ hmeanU
  simp only [Gamma, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hposE, hmeanU⟩

lemma cBlockValue_otherCBlockFamilyOfExtSample
    (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    {Uset : Finset V} {yI : ↥rt.I}
    (s : rt.ExtSample U Uset yI)
    (idx : rt.OtherCBlockIndex D C r1 r2) :
    rt.cBlockValue D C r1 r2 (rt.otherCBlockFamilyOfExtSample D C r1 r2 s) idx =
      s.1.2 (rt.rootSingleton D (rt.cBlockRoot D C idx.1)) := by
  classical
  rcases idx with ⟨⟨b, hb⟩, hsel⟩
  cases b with
  | inl J => exact False.elim hb
  | inr r =>
      change rt.cBlockValue D C r1 r2 (rt.otherCBlockFamilyOfExtSample D C r1 r2 s)
          ⟨⟨Sum.inr r, hb⟩, hsel⟩ = s.1.2 (rt.rootSingleton D r)
      have hval : rt.cBlockValue D C r1 r2 (rt.otherCBlockFamilyOfExtSample D C r1 r2 s)
          ⟨⟨Sum.inr r, hb⟩, hsel⟩ =
          (rt.otherCBlockFamilyOfExtSample D C r1 r2 s)
            ⟨⟨Sum.inr r, hb⟩, hsel⟩ (rt.rootSingleton D r) := rfl
      rw [hval]
      have hbase : (rt.otherCBlockFamilyOfExtSample D C r1 r2 s)
          ⟨⟨Sum.inr r, hb⟩, hsel⟩ =
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) s.1.2) (Sum.inr r) := by
        unfold otherCBlockFamilyOfExtSample
        rw [rt.cBlockFamilySplit_snd_apply]
      rw [hbase, LeafCondition.blockEquiv_apply]

lemma otherCBlockFamily_classPreserving_of_IsGlobalEmbedding
    (B : BipartiteHost U) (D C : Finset V) (r1 r2 : ↥(rt.Rset D))
    {Uset : Finset V} {yI : ↥rt.I}
    (s : rt.ExtSample U Uset yI)
    (hG : rt.IsGlobalEmbedding B s.1) :
    ∀ idx : rt.OtherCBlockIndex D C r1 r2,
      B.colour (rt.cBlockValue D C r1 r2
          (rt.otherCBlockFamilyOfExtSample D C r1 r2 s) idx) =
        rt.otherCBlockTreeClass D C r1 r2 idx := by
  classical
  intro idx
  rw [rt.cBlockValue_otherCBlockFamilyOfExtSample]
  rcases idx with ⟨⟨b, hb⟩, hsel⟩
  cases b with
  | inl J => exact False.elim hb
  | inr r =>
      have hfull := hG.1.1 (rt.rootSingleton D r).1
      rw [rt.fullMap_root] at hfull
      change B.colour (s.1.2 (rt.rootSingleton D r)) = rt.colour r.1
      exact hfull

lemma comparisonEvent_exists
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (ε : ℝ) (s : rt.ExtSample U Uset yI)
    (hcomp : s ∈ rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) :
    ∃ z' : ↥(rt.Bset Uset \ {yI.1}) → U,
      s.2 = some z' ∧
      rt.theta B hpos hE D K hU yI (rt.localW Uset s.1)
          (rt.zOnB Uset yI.1 s.1.1) (s.1.1 yI) ≤
        rt.theta B hpos hE D K hU yI (rt.localW Uset s.1) z' (s.1.1 yI) ∧
      ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI (rt.localW Uset s.1)
          (s.1.1 yI) := by
  classical
  have h := hcomp
  unfold comparisonEvent at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  cases h2 : s.2 with
  | none =>
      rw [h2] at h
      simp at h
  | some z' =>
      rw [h2] at h
      refine ⟨z', rfl, ?_, ?_⟩
      · simpa using h.1
      · simpa using h.2

set_option maxHeartbeats 4000000 in
lemma acceptedWeight_pos_implies_GoodCore
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (ε : ℝ)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hyA : yI ∈ A)
    (s : rt.ExtSample U Uset yI)
    (hacc : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB)
    (hx : s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g) :
    rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA
      (rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
        (A.image Subtype.val) r1 r2 s) := by
  classical
  have hacc' := hacc
  unfold acceptanceEvent at hacc'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hacc'
  obtain ⟨hphaseEv, hEmb, hcomp⟩ := hacc'
  obtain ⟨z', hs2, htheta, hsigma⟩ := rt.comparisonEvent_exists B hpos hE D K hUset
    uI yI huU hyB ε s hcomp
  let P := rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
    (A.image Subtype.val) r1 r2 s
  have hW := rt.rootRecordOfParam_eq_of_param (U := U) D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 h12 P.1 P.2.1 P.2.2 s rfl
  let a : U := rt.candidateYOfParam D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 g P.1 P.2.1 P.2.2 hyA
  have hCy : yI.1 ∈ A.image Subtype.val :=
    Finset.mem_image.mpr ⟨yI, hyA, rfl⟩
  have hx' : (fun d : ↥(A.image Subtype.val) => s.1.1 ⟨d.1, hCI d.2⟩) =
      g s.1.2 := by
    have h := hx
    unfold LeafCondition.xAssignEvent at h
    simpa using h
  have hxy := congrFun hx' ⟨yI.1, hCy⟩
  have hsubI : (⟨yI.1, hCI hCy⟩ : ↥rt.I) = yI := Subtype.ext rfl
  rw [hsubI] at hxy
  rw [← hW] at hxy
  have ha : a = s.1.1 yI := by
    change g (rt.rootRecordOfParam D Uset hUset A yI hAD hDI
      (A.image Subtype.val) rfl r1 r2 P.1 P.2.1 P.2.2) ⟨yI.1, hCy⟩ = s.1.1 yI
    exact hxy.symm
  have hBlocal : rt.localB Uset s.1 =
      rt.boundaryRecord Uset yI (s.1.1 yI) P.1.2.1 :=
    (rt.localB_eq_boundaryRecord_iff yI hyB s.1 (s.1.1 yI) P.1.2.1).mpr ⟨rfl, rfl⟩
  have hWlocal : rt.localW Uset s.1 = P.1.1 := rfl
  have hΓres := rt.phaseEvent_Gamma_of_mem B hpos hE D hDI K h τ hUset yI hyB
    hphase.1 s.1 hphaseEv P.1.1 (s.1.1 yI) P.1.2.1 hWlocal hBlocal
  unfold GoodCore
  dsimp only [P, recordParamOfExtSample, selectedDataOfExtSample]
  rw [hs2]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · change P.1.2.1 ∈ rt.Gamma B hpos hE D K h hUset yI hyB τ P.1.1 a
    rw [ha]
    exact hΓres
  · change rt.theta B hpos hE D K hUset yI P.1.1 P.1.2.1 a ≤
      rt.theta B hpos hE D K hUset yI P.1.1 z' a
    rw [ha]
    exact htheta
  · change ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hUset yI P.1.1 a
    rw [ha]
    exact hsigma
  · simpa using rt.otherCBlockFamily_classPreserving_of_IsGlobalEmbedding B D
      (A.image Subtype.val) r1 r2 s hEmb

lemma blockEquiv_phaseBlockEquiv_symm
    (p : BlockPhase (rt := rt) U D) :
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D))
      (((rt.phaseBlockEquiv (U := U) D).symm p).2) = p.2 := by
  change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D))
      ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm p.2) = p.2
  exact (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)).apply_symm_apply p.2

lemma localW_eq_of_eventW
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D))
    (O : rt.OutsideData (U := U) D Uset A yI)
    (p : BlockPhase (rt := rt) U D) (s : rt.ExtSample U Uset yI)
    (hp_other : (fun b : rt.OtherBlockIndex D r1 r2 => p.2 b.1) =
      rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2)
    (hWloc : rt.localW Uset ((rt.phaseBlockEquiv (U := U) D).symm p) = O.1) :
    rt.localW Uset s.1 = O.1 := by
  classical
  let bU : rt.BlockIndex D := Sum.inl ⟨Uset, hUset⟩
  have hb1 : bU ≠ Sum.inr r1 := by simp [bU]
  have hb2 : bU ≠ Sum.inr r2 := by simp [bU]
  let idx : rt.OtherBlockIndex D r1 r2 := ⟨bU, hb1, hb2⟩
  have hpidx := congrFun hp_other idx
  dsimp only [otherBlockFamilyOfRoot] at hpidx
  have hphaseW := rt.blockEquiv_phaseBlockEquiv_symm (U := U) (D := D) p
  have hphase_block := rt.blockEquiv_inl_eq_rootBlockFunEquiv_localW D hUset
    ((rt.phaseBlockEquiv (U := U) D).symm p)
  have hL : p.2 bU = (rt.rootBlockFunEquiv (U := U) Uset) O.1 := by
    have h := congrFun hphaseW bU
    rw [hphase_block, hWloc] at h
    exact h.symm
  have hS : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) s.1.2) bU =
      (rt.rootBlockFunEquiv (U := U) Uset) O.1 := by
    rw [← hpidx, hL]
  have hSblock := rt.blockEquiv_inl_eq_rootBlockFunEquiv_localW D hUset s.1
  have heq : (rt.rootBlockFunEquiv (U := U) Uset) (rt.localW Uset s.1) =
      (rt.rootBlockFunEquiv (U := U) Uset) O.1 := by
    rw [← hSblock, hS]
  exact (rt.rootBlockFunEquiv (U := U) Uset).injective heq

lemma wOut_eq_of_eventO0
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D))
    (hr1 : rt.cBlockPred D C (Sum.inr r1)) (hr2 : rt.cBlockPred D C (Sum.inr r2))
    (O : rt.OutsideData (U := U) D Uset A yI)
    (p : BlockPhase (rt := rt) U D) (s : rt.ExtSample U Uset yI)
    (hp_other : (fun b : rt.OtherBlockIndex D r1 r2 => p.2 b.1) =
      rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2)
    (hO0block : ∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      p.2 b.1 = fun r : ↥(rt.rootBlockIndex D b.1) =>
        O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 b.2 r r.2⟩) :
    (fun r : ↥(rt.O0Root A Uset) =>
      s.1.2 ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
        (Finset.mem_sdiff.mp r.2).1⟩) = O.2.2.2 := by
  classical
  have hconds : ∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2) b.1 =
        fun r : ↥(rt.rootBlockIndex D b.1) =>
          O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 b.2
            r r.2⟩ := by
    intro b
    have hC : ¬ rt.cBlockPred D C b.1 := by
      intro hc
      exact b.2 (rt.blockInS_of_cBlockPred D Uset hUset A hAD C hCimg b.1 hc)
    have hnot1 : b.1 ≠ Sum.inr r1 := by
      intro h
      apply hC
      rw [h]
      exact hr1
    have hnot2 : b.1 ≠ Sum.inr r2 := by
      intro h
      apply hC
      rw [h]
      exact hr2
    let oidx : rt.OtherBlockIndex D r1 r2 := ⟨b.1, hnot1, hnot2⟩
    have hpub := congrFun hp_other oidx
    dsimp only [otherBlockFamilyOfRoot] at hpub
    exact hpub.symm.trans (hO0block b)
  have hpoint := (rt.wOutBlockConditions_iff_restrictO0Root D Uset hUset A hAD hDI
    s.1.2 O.2.2.2).mp hconds
  funext r
  exact hpoint r

lemma otherCBlockFamily_eq_of_eventCond
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (r1 r2 : ↥(rt.Rset D))
    (wRest : rt.OtherCBlockFamily (U := U) D C r1 r2)
    (p : BlockPhase (rt := rt) U D) (s : rt.ExtSample U Uset yI)
    (hp_other : (fun b : rt.OtherBlockIndex D r1 r2 => p.2 b.1) =
      rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2)
    (hcond : p ∈ rt.otherCBlockCond (U := U) r1 r2 wRest) :
    rt.otherCBlockFamilyOfExtSample (U := U) D C r1 r2 s = wRest := by
  classical
  have hcond' : (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).2 = wRest := by
    have h := hcond
    unfold otherCBlockCond at h
    simpa using h
  funext idx
  let b : rt.BlockIndex D := idx.1.1
  have hb1 : b ≠ Sum.inr r1 := fun h => idx.2 (Or.inl h)
  have hb2 : b ≠ Sum.inr r2 := fun h => idx.2 (Or.inr h)
  let oidx : rt.OtherBlockIndex D r1 r2 := ⟨b, hb1, hb2⟩
  have hpub := congrFun hp_other oidx
  dsimp only [otherBlockFamilyOfRoot] at hpub
  have hsplit_p : (rt.cBlockFamilySplit (U := U) D C r1 r2 (rt.cPartOf D C p)).2 idx =
      p.2 b := by
    rw [rt.cBlockFamilySplit_snd_apply]
    rfl
  have hR : p.2 b = wRest idx := by
    rw [← hsplit_p]
    exact congrFun hcond' idx
  have hL : (rt.otherCBlockFamilyOfExtSample (U := U) D C r1 r2 s) idx =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) s.1.2) b := by
    unfold otherCBlockFamilyOfExtSample
    rw [rt.cBlockFamilySplit_snd_apply]
  rw [hL]
  exact hpub.symm.trans hR

noncomputable def recordOfExtSample
    {Uset : Finset V} {yI : ↥rt.I} (D : Finset V)
    (r1 r2 : ↥(rt.Rset D)) (s : rt.ExtSample U Uset yI) :
    (↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U) ×
      rt.ResampleData U Uset yI :=
  (s.1.1,
    rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2,
    rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s)

lemma recordOfExtSample_assemble
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2
        (rt.assemble hU r1 r2 x g rdata) = (x, g, rdata) := by
  classical
  unfold recordOfExtSample
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact rt.otherBlockFamilyOfRoot_assemble hU r1 r2 x g rdata
    · exact rt.selectedDataOfExtSample_assemble hU r1 r2 h12 x g rdata

noncomputable instance resampleDataDecidableEq
    (Uset : Finset V) (yI : ↥rt.I) :
    DecidableEq (rt.ResampleData U Uset yI) :=
  Classical.decEq _

set_option maxHeartbeats 2000000 in
lemma extendedLaw_map_recordOfExtSample
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2) =
      (rt.innerLaw B hpos hE).bind (fun x =>
        (rt.otherBlockLaw B hpos D K x r1 r2).bind (fun g =>
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn x g).map (fun rdata => (x, g, rdata)))) := by
  classical
  rw [rt.extendedLaw_eq_bind_extendedKernelLaw]
  rw [FinProb.map_bind]
  unfold extendedKernelLaw
  simp_rw [FinProb.map_bind]
  simp_rw [FinProb.map_map]
  have hcomp : ∀ (x : ↥rt.I → U)
      (g : (b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U),
      (rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 ∘
        fun rdata : rt.ResampleData U Uset yI => rt.assemble hU r1 r2 x g rdata) =
        fun rdata => (x, g, rdata) := by
    intro x g
    funext rdata
    exact rt.recordOfExtSample_assemble hU r1 r2 h12 x g rdata
  simp_rw [hcomp]

lemma rootLaw_map_otherBlocks_pair
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map
        (fun w : ↥rt.R → U =>
          (x, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 w)) =
      (rt.otherBlockLaw B hpos D K x r1 r2).map (fun g => (x, g)) := by
  classical
  have hR := rt.rootLaw_map_otherBlocks_eq_otherBlockLaw B hpos D K r1 r2 x
  rw [← hR]
  rw [FinProb.map_map]
  rfl

lemma innerLaw_bind_otherBlockLaw_mass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    ((rt.innerLaw B hpos hE).bind (fun x =>
        (rt.otherBlockLaw B hpos D K x r1 r2).map (fun g => (x, g)))).mass (x, g) =
      (rt.innerLaw B hpos hE).mass x *
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g := by
  classical
  rw [FinProb.bind_apply]
  rw [Finset.sum_eq_single x]
  · simp [FinProb.map_apply]
  · intro x' _ hx'
    rw [FinProb.map_apply]
    have hsum : (∑ a,
        if (x', a) = (x, g) then
          (rt.otherBlockLaw B hpos D K x' r1 r2).mass a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      have hneq : (x', a) ≠ (x, g) := by
        intro h
        exact hx' (congrArg Prod.fst h)
      simp [hneq]
    rw [hsum, mul_zero]
  · intro hnot
    simp at hnot

set_option maxHeartbeats 2000000 in
lemma extendedLaw_map_otherBlocks_mass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2))).mass (x, g) =
      (rt.innerLaw B hpos hE).mass x *
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g := by
  classical
  rw [rt.extendedLaw_map_otherBlocks_eq_innerPhaseLaw]
  have hbind : ((rt.innerPhaseLaw B hpos hE D K).map
      (fun ω : rt.Sample U =>
        (ω.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 ω.2))) =
      (rt.innerLaw B hpos hE).bind (fun x =>
        (rt.otherBlockLaw B hpos D K x r1 r2).map (fun g => (x, g))) := by
    unfold innerPhaseLaw phaseLaw
    rw [FinProb.map_bind]
    apply FinProb.bind_congr
    intro x
    rw [FinProb.map_map]
    change (rt.rootLaw B hpos D K x).map
      (fun w : ↥rt.R → U =>
        (x, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 w)) = _
    exact rt.rootLaw_map_otherBlocks_pair B hpos D K r1 r2 x
  rw [hbind]
  exact rt.innerLaw_bind_otherBlockLaw_mass B hpos hE D K r1 r2 x g

set_option maxHeartbeats 2000000 in
lemma extendedLaw_record_mass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2)).mass
        (x, g, rdata) =
      (rt.innerLaw B hpos hE).mass x *
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata := by
  classical
  rw [rt.extendedLaw_map_recordOfExtSample (h12 := h12)]
  rw [FinProb.bind_apply]
  rw [Finset.sum_eq_single x]
  · rw [FinProb.bind_apply]
    rw [Finset.sum_eq_single g]
    · rw [FinProb.map_apply]
      simp
      ring
    · intro g' _ hg'
      rw [FinProb.map_apply]
      have hsum : (∑ rdata' : rt.ResampleData U Uset yI,
          if (x, g', rdata') = (x, g, rdata) then
            (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn x g').mass rdata' else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro rdata' _
        have hneq : (x, g', rdata') ≠ (x, g, rdata) := by
          intro hpair
          apply hg'
          exact congrArg (fun p => p.2.1) hpair
        simp [hneq]
      rw [hsum, mul_zero]
    · intro hnot
      simp at hnot
  · intro x' _ hx'
    have hinner : ((rt.otherBlockLaw B hpos D K x' r1 r2).bind
        (fun g' => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU
          uI yI huU hyB r1 r2 hn x' g').map
          (fun rdata' => (x', g', rdata')))).mass (x, g, rdata) = 0 := by
      rw [FinProb.bind_apply]
      apply Finset.sum_eq_zero
      intro g' _
      rw [FinProb.map_apply]
      have hsum : (∑ rdata' : rt.ResampleData U Uset yI,
          if (x', g', rdata') = (x, g, rdata) then
            (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn x' g').mass rdata' else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro rdata' _
        have hneq : (x', g', rdata') ≠ (x, g, rdata) := by
          intro hpair
          exact hx' (congrArg (fun p => p.1) hpair)
        simp [hneq]
      rw [hsum, mul_zero]
    rw [hinner, mul_zero]
  · intro hnot
    simp at hnot

set_option maxHeartbeats 4000000 in
lemma extendedLaw_record_prob_factor
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (S : Finset ((↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U)))
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hf : ∀ p ∈ S, rt.fOf hU r1 r2 p.2 = f)
    (hb : ∀ p ∈ S, rt.bOf hyB p.1 = b)
    (x0 : ↥rt.I → U)
    (g0 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf0 : rt.fOf hU r1 r2 g0 = f)
    (hb0 : rt.bOf hyB x0 = b)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈ S ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata)) =
      ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).map
          (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2))).prob S *
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x0 g0).mass rdata := by
  classical
  let R : Finset ((↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U) ×
      rt.ResampleData U Uset yI) :=
    Finset.univ.filter (fun r => (r.1, r.2.1) ∈ S ∧ r.2.2 = rdata)
  let fR : ((↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U)) →
      ((↥rt.I → U) ×
        ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U) ×
        rt.ResampleData U Uset yI) :=
    fun p => (p.1, p.2, rdata)
  let Kval : ℝ :=
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x0 g0).mass rdata
  have hpre : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈ S ∧
          rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata) =
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s ∈ R) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold recordOfExtSample
    have hRmem :
        (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2,
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s) ∈ R ↔
          ((s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈ S ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata) := by
      unfold R
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hRmem]
  rw [hpre]
  rw [FinProb.prob_preimage_eq_map_prob]
  have hRimage : R = S.image fR := by
    apply Finset.ext
    intro r
    simp only [R, fR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hp, hrd⟩
      refine ⟨(r.1, r.2.1), hp, ?_⟩
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact hrd.symm
    · rintro ⟨p, hp, rfl⟩
      simp [fR, hp]
  have hinj : Set.InjOn fR (S : Set _) := by
    intro p hp p' hp' h
    have h1 : p.1 = p'.1 := congrArg (fun r => r.1) h
    have h2 : p.2 = p'.2 := congrArg (fun r => r.2.1) h
    exact Prod.ext h1 h2
  conv_lhs => rw [FinProb.prob]
  rw [hRimage, Finset.sum_image hinj]
  have hsum : (∑ p ∈ S,
        ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn).map
            (rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2)).mass (fR p)) =
      ∑ p ∈ S,
        (rt.innerLaw B hpos hE).mass p.1 *
          (rt.otherBlockLaw B hpos D K p.1 r1 r2).mass p.2 *
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn p.1 p.2).mass rdata := by
    apply Finset.sum_congr rfl
    intro p hp
    change ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn).map
        (rt.recordOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2)).mass
        (p.1, p.2, rdata) = _
    rw [rt.extendedLaw_record_mass (h12 := h12)]
  have hkernel (p : (↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U))
      (hp : p ∈ S) :
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn p.1 p.2).mass rdata =
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x0 g0).mass rdata := by
    have hker := rt.extendedKernel_eq_of_fOf_eq_of_bOf_eq B hpos hE D hDI K h δ τ
      c0 hphase hU uI yI huU hyB r1 r2 hn
      (x1 := p.1) (x2 := x0) (g1 := p.2) (g2 := g0)
      (by rw [hf p hp, hf0]) (by rw [hb p hp, hb0])
    rw [hker]
  have hfactor :
      (∑ p ∈ S,
        (rt.innerLaw B hpos hE).mass p.1 *
          (rt.otherBlockLaw B hpos D K p.1 r1 r2).mass p.2 *
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn p.1 p.2).mass rdata) =
      (∑ p ∈ S,
        (rt.innerLaw B hpos hE).mass p.1 *
          (rt.otherBlockLaw B hpos D K p.1 r1 r2).mass p.2) * Kval := by
    calc
      _ = ∑ p ∈ S,
          ((rt.innerLaw B hpos hE).mass p.1 *
            (rt.otherBlockLaw B hpos D K p.1 r1 r2).mass p.2) * Kval := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [hkernel p hp]
      _ = (∑ p ∈ S,
            (rt.innerLaw B hpos hE).mass p.1 *
              (rt.otherBlockLaw B hpos D K p.1 r1 r2).mass p.2) * Kval := by
            rw [Finset.sum_mul]
  have hmarg :
      ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).map
          (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2))).prob S =
      ∑ p ∈ S,
        (rt.innerLaw B hpos hE).mass p.1 *
          (rt.otherBlockLaw B hpos D K p.1 r1 r2).mass p.2 := by
    rw [FinProb.prob]
    apply Finset.sum_congr rfl
    intro p hp
    exact rt.extendedLaw_map_otherBlocks_mass B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn p.1 p.2
  rw [hsum, hfactor, hmarg]

set_option maxHeartbeats 4000000 in
lemma phaseLawBlock_outsideEvent_otherCBlock
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I) (hA1 : insert y A1 = A)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (hn : 0 < B.n) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther) =
      (rt.phaseLawBlock B hpos hE D K).prob
          (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) *
        rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
          (rt.extendOutsideX B hn y A1 x1) gOther := by
  classical
  have hInv : ∀ (x : ↥rt.I → U)
      (yblk yblk' : (b : rt.BlockIndex D) →
        ↥(rt.rootBlockIndex D b) → U),
      (∀ b : {b : rt.BlockIndex D //
          ¬ rt.cBlockPred D (A.image Subtype.val) b}, yblk b.1 = yblk' b.1) →
        (((x, yblk) ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) ↔
          ((x, yblk') ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1)) := by
    intro x yblk yblk' hblk
    exact rt.outsidePhaseEvent_indep_nonC D Uset hUset hDI A y hAD
      zV f xOut wOut A1 x1 x yblk yblk' hblk
  have hxC : ∀ (p : BlockPhase (rt := rt) U D),
      p ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 →
        ∀ (v : ↥rt.I), v.1 ∈ (A.image Subtype.val : Finset V) →
          p.1 v = rt.extendOutsideX B hn y A1 x1 v := by
    intro p hp v hv
    exact rt.outsidePhaseEvent_xC_eq B hn D Uset hDI A y zV f xOut wOut A1
      hA1 x1 p hp v hv
  exact rt.phaseLawBlock_prob_otherCBlock_fixed B hpos hE D K
    (A.image Subtype.val) r1 r2 (rt.extendOutsideX B hn y A1 x1)
    (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1)
    hInv hxC gOther

set_option maxHeartbeats 8000000 in
theorem phaseLawBlock_outsideEvent_otherCBlock_bound
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hAD : A.image Subtype.val ⊆ D)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset) (hyB : y.1 ∈ rt.Bset Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (A1 : Finset ↥rt.I) (hyA1 : y ∉ A1)
    (hA1 : insert y A1 = A)
    (hH1 : ((innerGraph rt).induce (insert y A1 : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree)
    (hnoCross1 : ∀ a ∈ A1,
      ∀ b ∈ Finset.univ \ (insert y A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (f : ↥(rt.Rset Uset) → U)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (a : U) (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (hx1 : x1 ⟨y, by simp⟩ = a)
    (hposO : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A y zV f xOut wOut))
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hGamma : zV ∈ rt.Gamma B hpos hE D K h hUset y hyB τ f a)
    (C : Finset V) (hCimg : A.image Subtype.val = C)
    (hC : C ∈ rt.components (rt.I \ D)) (hCI : C ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D C r1 r2)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther) ≤
      (2 * (κ : ℝ) ^ (Fintype.card ↥C : ℝ) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card ↥C : ℝ) - 1))) *
        (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
        (rt.theta B hpos hE D K hUset y f zV a / B.nu a) *
        rt.otherCBlockProd B hpos D K C r1 r2
          (rt.extendOutsideX B hn y A1 x1) gOther := by
  classical
  subst C
  have hfac := rt.phaseLawBlock_outsideEvent_otherCBlock B hpos hE D hDI K h δ τ c0
    hphase hUset A y hAD zV f xOut wOut A1 hA1 x1 r1 r2 gOther hn
  have hEeq := rt.phaseLawBlock_outsidePhaseEvent_prob B hpos hE D K Uset hDI A y
    zV f xOut wOut A1 x1
  have hout := rt.phaseLaw_outside_factor B hpos hE D hDI K Uset hUset A y u hAD
    hyA huU hyB hBA hnoCross A1 hyA1 hA1 hH1 hH2 hnoCross1 f zV xOut wOut a x1
    hx1 hposO h τ hGamma hNr hn
  have hatomPhase := rt.innerPhaseLaw_prob_eventS1 B hpos hE D K y A1 x1
  have hatom := rt.innerLaw_eventS1_atom_le B hpos hE D hDI A y A1 hA1 x1
    (A.image Subtype.val) rfl hC hCI hNr hn hκ1
  have hpO : 0 ≤ (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A y zV f xOut wOut) :=
    (rt.innerPhaseLaw B hpos hE D K).prob_nonneg _
  have hθ : 0 ≤ rt.theta B hpos hE D K hUset y f zV a / B.nu a :=
    div_nonneg (rt.theta_nonneg B hpos hE D K hUset y f zV a)
      (le_of_lt (B.nu_pos hNr hn a))
  have hR : 0 ≤ rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
      (rt.extendOutsideX B hn y A1 x1) gOther :=
    rt.otherCBlockProd_nonneg B hpos D K (A.image Subtype.val) r1 r2
      (rt.extendOutsideX B hn y A1 x1) gOther
  calc
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther)
        = (rt.phaseLawBlock B hpos hE D K).prob
            (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) *
            rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
              (rt.extendOutsideX B hn y A1 x1) gOther := hfac
    _ = (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.eventS1 y A1 x1 ∩
            rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
          rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
            (rt.extendOutsideX B hn y A1 x1) gOther := by rw [hEeq]
    _ = ((rt.innerPhaseLaw B hpos hE D K).prob (rt.eventS1 y A1 x1) *
          (rt.innerPhaseLaw B hpos hE D K).prob
            (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
          (rt.theta B hpos hE D K hUset y f zV a / B.nu a)) *
          rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
            (rt.extendOutsideX B hn y A1 x1) gOther := by
          rw [hout]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
    _ = (((rt.innerLaw B hpos hE).prob
            (Finset.univ.filter (fun x : ↥rt.I → U =>
              (fun s : ↥(insert y A1 : Set ↥rt.I) => x s.1) = x1))) *
          (rt.innerPhaseLaw B hpos hE D K).prob
            (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
          (rt.theta B hpos hE D K hUset y f zV a / B.nu a)) *
          rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
            (rt.extendOutsideX B hn y A1 x1) gOther := by rw [hatomPhase]
    _ ≤ ((2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
          ((B.n : ℝ) * (B.avgDegree : ℝ) ^
            ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1))) *
          (rt.innerPhaseLaw B hpos hE D K).prob
            (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
          (rt.theta B hpos hE D K hUset y f zV a / B.nu a)) *
          rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
            (rt.extendOutsideX B hn y A1 x1) gOther := by
          refine mul_le_mul_of_nonneg_right ?_ hR
          refine mul_le_mul_of_nonneg_right ?_ hθ
          exact mul_le_mul_of_nonneg_right hatom hpO

set_option maxHeartbeats 4000000 in
lemma outsidePhaseEvent_otherCBlock_preimage
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2) :
    (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
      rt.otherCBlockCond (U := U) r1 r2 gOther) =
      Finset.univ.filter (fun p : BlockPhase (rt := rt) U D =>
        rt.projOther (U := U) D r1 r2 p ∈
          (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
            rt.otherCBlockCond (U := U) r1 r2 gOther).image
            (rt.projOther (U := U) D r1 r2)) := by
  classical
  let F : Finset (BlockPhase (rt := rt) U D) :=
    rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
      rt.otherCBlockCond (U := U) r1 r2 gOther
  change F = Finset.univ.filter (fun p : BlockPhase (rt := rt) U D =>
    rt.projOther (U := U) D r1 r2 p ∈
      F.image (rt.projOther (U := U) D r1 r2))
  apply Finset.ext
  intro p'
  constructor
  · intro hp'
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p', hp', rfl⟩⟩
  · intro hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hpF, hproj⟩
    have hE : p ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 :=
      (Finset.mem_inter.mp hpF).1
    have hOther : p ∈ rt.otherCBlockCond (U := U) r1 r2 gOther :=
      (Finset.mem_inter.mp hpF).2
    have hproj' : rt.projOther (U := U) D r1 r2 p' = rt.projOther (U := U) D r1 r2 p :=
      hproj.symm
    have hx : p'.1 = p.1 := congrArg (fun q => q.1) hproj'
    have hblk : ∀ b : rt.OtherBlockIndex D r1 r2, p'.2 b.1 = p.2 b.1 := by
      intro b
      exact congrFun (congrArg (fun q => q.2) hproj') b
    have hE' : p' ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 := by
      have hind := rt.outsidePhaseEvent_indep_nonC D Uset hUset hDI A y hAD
        zV f xOut wOut A1 x1 p'.1 p'.2 p.2 (by
          intro b
          have hbne1 : b.1 ≠ Sum.inr r1 := by
            intro h
            exact b.2 (by rw [h]; exact hr1)
          have hbne2 : b.1 ≠ Sum.inr r2 := by
            intro h
            exact b.2 (by rw [h]; exact hr2)
          exact hblk ⟨b.1, hbne1, hbne2⟩)
      have h2 : (p'.1, p.2) = p := by
        rw [hx]
      have hE2 : (p'.1, p.2) ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 := by
        simpa [h2] using hE
      have hE3 : (p'.1, p'.2) ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 :=
        hind.mpr hE2
      simpa using hE3
    have hOtherPart :
        (rt.cBlockFamilySplit D (A.image Subtype.val) r1 r2
            (rt.cPartOf D (A.image Subtype.val) p')).2 =
          (rt.cBlockFamilySplit D (A.image Subtype.val) r1 r2
            (rt.cPartOf D (A.image Subtype.val) p)).2 := by
      funext b
      have hbne1 : b.1.1 ≠ Sum.inr r1 := fun h => b.2 (Or.inl h)
      have hbne2 : b.1.1 ≠ Sum.inr r2 := fun h => b.2 (Or.inr h)
      have h := hblk ⟨b.1.1, hbne1, hbne2⟩
      change p'.2 b.1.1 = p.2 b.1.1
      exact h
    have hOther' : p' ∈ rt.otherCBlockCond (U := U) r1 r2 gOther := by
      have hOtherEq : (rt.cBlockFamilySplit D (A.image Subtype.val) r1 r2
          (rt.cPartOf D (A.image Subtype.val) p)).2 = gOther :=
        (rt.mem_otherCBlockCond_iff D (A.image Subtype.val) r1 r2 gOther p).mp hOther
      rw [rt.mem_otherCBlockCond_iff D (A.image Subtype.val) r1 r2 gOther p']
      rw [hOtherPart]
      exact hOtherEq
    exact Finset.mem_inter.mpr ⟨hE', hOther'⟩

set_option maxHeartbeats 4000000 in
lemma extendedLaw_marginal_prob_phaseEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (hn : 0 < B.n) :
    ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2))).prob
        ((rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther).image
          (rt.projOther (U := U) D r1 r2)) =
      (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther) := by
  classical
  rw [rt.extendedLaw_map_otherBlocks_eq_phaseLawBlock_marginal B hpos hE D hDI K h δ τ
    c0 hphase hUset uI yI huU hyB r1 r2 hn]
  have hpre := rt.outsidePhaseEvent_otherCBlock_preimage D Uset hUset hDI A y hAD
    zV f xOut wOut A1 x1 r1 r2 hr1 hr2 gOther
  have hprob := FinProb.prob_preimage_eq_map_prob (p := rt.phaseLawBlock B hpos hE D K)
    (f := rt.projOther (U := U) D r1 r2)
    (S := (rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
      rt.otherCBlockCond (U := U) r1 r2 gOther).image
      (rt.projOther (U := U) D r1 r2))
  conv_rhs => rw [hpre]
  rw [hprob]

lemma fOf_otherBlockFamilyOfRoot_eq_of_mem_outsidePhaseEvent
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (p : BlockPhase (rt := rt) U D)
    (hp : p ∈ rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1) :
    rt.fOf hUset r1 r2 (fun b : rt.OtherBlockIndex D r1 r2 => p.2 b.1) = f := by
  classical
  have hpOut : (rt.phaseBlockEquiv U D).symm p ∈
      rt.outsideEvent D Uset hDI A y zV f xOut wOut := by
    unfold outsidePhaseEvent at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (Finset.mem_inter.mp hp).2
  unfold outsideEvent at hpOut
  simp only [eventOutside, Finset.mem_filter, Finset.mem_univ, true_and] at hpOut
  let w : ↥rt.R → U := (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)).symm p.2
  have hrest : rt.restrictRset (rt.I \ (A.image Subtype.val)) w =
      rt.wOutFull A Uset f wOut := by
    simpa [w, phaseBlockEquiv] using hpOut.2
  have hblock := (rt.wOutFull_eq_iff D Uset hUset A hAD hDI f wOut w).mp hrest
  have hbw : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)) w = p.2 := by
    simp [w]
  have hsend : p.2 (Sum.inl ⟨Uset, hUset⟩) = (rt.rootBlockFunEquiv (U := U) Uset) f := by
    have hb := hblock.1
    rw [hbw] at hb
    exact hb
  unfold fOf
  have hold : (fun b : rt.OtherBlockIndex D r1 r2 => p.2 b.1) (rt.oldBlockIdx hUset r1 r2) =
      p.2 (Sum.inl ⟨Uset, hUset⟩) := by
    rfl
  rw [hold, hsend]
  exact (rt.rootBlockFunEquiv (U := U) Uset).symm_apply_apply f

noncomputable def outsidePhaseBlockEvent
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2) :
    Finset (BlockPhase (rt := rt) U D) :=
  rt.outsidePhaseEvent D Uset hDI A y zV f xOut wOut A1 x1 ∩
    rt.otherCBlockCond (U := U) r1 r2 gOther

noncomputable def outsidePhaseBlockEventImage
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I)
    (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2) :
    Finset ((↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U)) :=
  (rt.outsidePhaseBlockEvent D Uset hDI A y zV f xOut wOut A1 x1 r1 r2 gOther).image
    (rt.projOther (U := U) D r1 r2)

lemma phaseLawBlock_outsidePhaseBlockEvent_prob_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (A : Finset ↥rt.I) (yI : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A yI) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I) (x1 : ↥(insert yI A1 : Set ↥rt.I) → U)
    (r1 r2 : ↥(rt.Rset D))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther) ≤
      (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.outsideEvent D Uset hDI A yI zV f xOut wOut) := by
  classical
  let F : Finset (BlockPhase (rt := rt) U D) :=
    rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther
  have hmap : (rt.phaseLawBlock B hpos hE D K).prob F =
      (rt.innerPhaseLaw B hpos hE D K).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          (rt.phaseBlockEquiv (U := U) D) ω ∈ F)) := by
    unfold phaseLawBlock
    rw [← FinProb.prob_preimage_eq_map_prob (p := rt.innerPhaseLaw B hpos hE D K)
      (f := rt.phaseBlockEquiv (U := U) D) (S := F)]
  rw [hmap]
  apply FinProb.prob_mono
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  have hω' := hω
  change (rt.phaseBlockEquiv (U := U) D) ω ∈
      rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther at hω'
  unfold outsidePhaseBlockEvent at hω'
  simp only [Finset.mem_inter] at hω'
  have hmem : (rt.phaseBlockEquiv (U := U) D).symm
      ((rt.phaseBlockEquiv (U := U) D) ω) ∈
      rt.eventS1 yI A1 x1 ∩
        rt.outsideEvent D Uset hDI A yI zV f xOut wOut := by
    have h := hω'.1
    unfold outsidePhaseEvent at h
    simpa using h
  rw [Equiv.symm_apply_apply] at hmem
  exact (Finset.mem_inter.mp hmem).2

lemma fiber_xAssign_mem_recordEvent
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (O : rt.OutsideData (U := U) D Uset A yI)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hfiber : rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
      (A.image Subtype.val) r1 r2 s = (O, rdata, wRest))
    (hx : s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g) :
    (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
        rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2
          A1 (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
            rfl r1 r2 A1 hA1 g O rdata wRest) r1 r2 wRest ∧
      rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata := by
  classical
  have hfiber0 := hfiber
  unfold recordParamOfExtSample at hfiber
  simp only [Prod.mk.injEq] at hfiber
  rcases hfiber with ⟨hO, hsel, hw⟩
  have hother := rt.otherBlockFamilyOfRoot_eq_param (U := U) D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 O rdata wRest s hfiber0
  have hW := rt.rootRecordOfParam_eq_of_param (U := U) D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 h12 O rdata wRest s hfiber0
  let p : BlockPhase (rt := rt) U D :=
    (s.1.1, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) s.1.2))
  have hps : (rt.phaseBlockEquiv (U := U) D).symm p = s.1 := by
    apply Prod.ext
    · rfl
    · change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm
          ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) s.1.2) = s.1.2
      exact (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm_apply_apply s.1.2
  have hS1 : s.1 ∈ rt.eventS1 yI A1
      (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val) rfl
        r1 r2 A1 hA1 g O rdata wRest) :=
    rt.xAssignEvent_implies_eventS1 (U := U) D Uset hUset A yI hAD hDI
      (A.image Subtype.val) rfl hCI A1 hA1 g O rdata r1 r2 wRest s hW hx
  have hOf : rt.localW Uset s.1 = O.1 := by
    have hf := congrArg Prod.fst hO
    unfold outsideDataOfSample at hf
    unfold localW at hf
    exact hf
  have hWmem : s.1 ∈ rt.eventW D hUset O.1 := by
    rw [rt.eventW_eq_localW D hUset O.1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hOf
  have hOz : rt.zOnB Uset yI.1 s.1.1 = O.2.1 := by
    have h := congrArg (fun x => x.2.1) hO
    unfold outsideDataOfSample at h
    exact h
  have hZmem : s.1 ∈ rt.eventZ Uset yI.1
      (rt.zToB Uset yI (rt.zOfB Uset yI O.2.1)) := by
    unfold eventZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rt.zToB_zOfB Uset yI O.2.1]
    exact hOz
  have hO0mem : s.1 ∈ rt.eventO0 D Uset hUset A hAD hDI yI O.2.2.1 O.2.2.2 := by
    unfold eventO0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro v
      have hxout := congrArg (fun x => x.2.2.1) hO
      unfold outsideDataOfSample at hxout
      exact congrFun hxout v
    · intro b
      have hwout := congrArg (fun x => x.2.2.2) hO
      unfold outsideDataOfSample at hwout
      exact (rt.wOutBlockConditions_iff_restrictO0Root D Uset hUset A hAD hDI
        s.1.2 O.2.2.2).mpr (fun r => congrFun hwout r) b
  have hOut : s.1 ∈ rt.outsideEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2 := by
    unfold outsideEvent
    rw [rt.eventOutside_eq_eventWZO0 D Uset hUset A yI hAD hDI hBA
      (rt.zOfB Uset yI O.2.1) O.1 O.2.2.1 O.2.2.2]
    simp only [Finset.mem_inter]
    exact ⟨⟨hWmem, hZmem⟩, hO0mem⟩
  have hp_phase : p ∈ rt.outsidePhaseEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2
      A1 (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
        rfl r1 r2 A1 hA1 g O rdata wRest) := by
    unfold outsidePhaseEvent
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hps]
    simp only [Finset.mem_inter]
    exact ⟨hS1, hOut⟩
  have hp_other : p ∈ rt.otherCBlockCond (U := U) r1 r2 wRest := by
    unfold otherCBlockCond
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (rt.otherCBlockFamilyOfExtSample (U := U) D (A.image Subtype.val)
      r1 r2 s) = wRest
    exact hw
  have hp_block : p ∈ rt.outsidePhaseBlockEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2
      A1 (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
        rfl r1 r2 A1 hA1 g O rdata wRest) r1 r2 wRest := by
    unfold outsidePhaseBlockEvent
    simp only [Finset.mem_inter]
    exact ⟨hp_phase, hp_other⟩
  refine ⟨?_, hsel⟩
  apply Finset.mem_image.mpr
  exact ⟨p, hp_block, rfl⟩

lemma recordEvent_mem_fiber_xAssign
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (O : rt.OutsideData (U := U) D Uset A yI)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (s : rt.ExtSample U Uset yI)
    (hrec : (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
        rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2
          A1 (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
            rfl r1 r2 A1 hA1 g O rdata wRest) r1 r2 wRest ∧
      rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata) :
    rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
        (A.image Subtype.val) r1 r2 s = (O, rdata, wRest) ∧
      s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g := by
  classical
  obtain ⟨himg, hsel⟩ := hrec
  rcases Finset.mem_image.mp himg with ⟨p, hp_block, hproj⟩
  have hp_x : p.1 = s.1.1 := congrArg Prod.fst hproj
  have hp_other : (fun b : rt.OtherBlockIndex D r1 r2 => p.2 b.1) =
      rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2 := congrArg Prod.snd hproj
  obtain ⟨hp_phase, hp_otherCond⟩ := Finset.mem_inter.mp hp_block
  have hp_phase' := hp_phase
  unfold outsidePhaseEvent at hp_phase'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_phase'
  obtain ⟨hS1, hOut⟩ := Finset.mem_inter.mp hp_phase'
  have hOut' := hOut
  unfold outsideEvent at hOut'
  rw [rt.eventOutside_eq_eventWZO0 D Uset hUset A yI hAD hDI hBA
    (rt.zOfB Uset yI O.2.1) O.1 O.2.2.1 O.2.2.2] at hOut'
  simp only [Finset.mem_inter] at hOut'
  obtain ⟨⟨hWmem, hZmem⟩, hO0mem⟩ := hOut'
  have hWloc : rt.localW Uset ((rt.phaseBlockEquiv (U := U) D).symm p) = O.1 := by
    have h := hWmem
    rw [rt.eventW_eq_localW D hUset O.1] at h
    simpa using h
  have hlocal : rt.localW Uset s.1 = O.1 :=
    rt.localW_eq_of_eventW (U := U) D Uset hUset A yI hAD hDI
      (A.image Subtype.val) rfl r1 r2 O p s hp_other hWloc
  have hz_phase : rt.zOnB Uset yI.1
      ((rt.phaseBlockEquiv (U := U) D).symm p).1 =
      rt.zToB Uset yI (rt.zOfB Uset yI O.2.1) := by
    have h := hZmem
    unfold eventZ at h
    simpa using h
  have hz : rt.zOnB Uset yI.1 s.1.1 = O.2.1 := by
    rw [rt.zToB_zOfB] at hz_phase
    change rt.zOnB Uset yI.1 p.1 = O.2.1 at hz_phase
    rwa [hp_x] at hz_phase
  have hO0' := hO0mem
  unfold eventO0 at hO0'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO0'
  obtain ⟨hxout_phase, hblock_phase⟩ := hO0'
  have hblock_p : ∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      p.2 b.1 = fun r : ↥(rt.rootBlockIndex D b.1) =>
        O.2.2.2 ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b.1 b.2 r r.2⟩ := by
    intro b
    have h := hblock_phase b
    rwa [rt.blockEquiv_phaseBlockEquiv_symm p] at h
  have hxout_s : (fun v : ↥(rt.O0X D Uset A yI) =>
      s.1.1 (rt.O0XtoR D Uset A yI hUset hDI v).1) = O.2.2.1 := by
    funext v
    have h := hxout_phase v
    change p.1 (rt.O0XtoR D Uset A yI hUset hDI v).1 = O.2.2.1 v at h
    rwa [hp_x] at h
  have hwOut : (fun r : ↥(rt.O0Root A Uset) =>
      s.1.2 ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val)
        (Finset.mem_sdiff.mp r.2).1⟩) = O.2.2.2 :=
    rt.wOut_eq_of_eventO0 (U := U) D Uset hUset A yI hAD hDI
      (A.image Subtype.val) rfl r1 r2 hr1 hr2 O p s hp_other hblock_p
  have hOdata : rt.outsideDataOfSample (U := U) D Uset A yI hUset hDI s.1 = O := by
    unfold outsideDataOfSample
    apply Prod.ext
    · exact hlocal
    · apply Prod.ext
      · exact hz
      · apply Prod.ext
        · exact hxout_s
        · exact hwOut
  have hotherC : rt.otherCBlockFamilyOfExtSample (U := U) D (A.image Subtype.val)
      r1 r2 s = wRest :=
    rt.otherCBlockFamily_eq_of_eventCond (U := U) D Uset hUset A yI hAD hDI
      (A.image Subtype.val) rfl r1 r2 wRest p s hp_other hp_otherCond
  have hfiber : rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
      (A.image Subtype.val) r1 r2 s = (O, rdata, wRest) := by
    unfold recordParamOfExtSample
    exact Prod.ext hOdata (Prod.ext hsel hotherC)
  have hW := rt.rootRecordOfParam_eq_of_param (U := U) D Uset hUset A yI hAD hDI
    (A.image Subtype.val) rfl r1 r2 h12 O rdata wRest s hfiber
  have hxAssign : s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g :=
    rt.eventS1_implies_xAssignEvent (U := U) D Uset hUset A yI hAD hDI hCI
      A1 hA1 g r1 r2 O rdata wRest s p hW hp_x hS1
  exact ⟨hfiber, hxAssign⟩

theorem fiber_inter_xAssign_eq_recordEvent
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (yI : ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (O : rt.OutsideData (U := U) D Uset A yI)
    (rdata : rt.ResampleData U Uset yI)
    (wRest : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2) :
    (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
          (A.image Subtype.val) r1 r2 s = (O, rdata, wRest)) ∩
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g)) =
    Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
      (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
          rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2
            A1 (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
              rfl r1 r2 A1 hA1 g O rdata wRest) r1 r2 wRest ∧
        rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata) := by
  classical
  ext s
  constructor
  · intro h
    rw [Finset.mem_inter] at h
    obtain ⟨hfib, hx⟩ := h
    have hfib' : rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
        (A.image Subtype.val) r1 r2 s = (O, rdata, wRest) := by
      simpa using hfib
    have hx' : s.1 ∈ LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g := by
      simpa using hx
    have hrec := rt.fiber_xAssign_mem_recordEvent (U := U) D Uset hUset A yI hAD hDI hCI
      A1 hA1 g r1 r2 h12 hr1 hr2 hBA O rdata wRest s hfib' hx'
    simpa using hrec
  · intro h
    have hrec : (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
          rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2
            A1 (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
              rfl r1 r2 A1 hA1 g O rdata wRest) r1 r2 wRest ∧
        rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s = rdata := by
      simpa using h
    obtain ⟨hfib, hx⟩ := rt.recordEvent_mem_fiber_xAssign (U := U) D Uset hUset A yI hAD hDI hCI
      A1 hA1 g r1 r2 h12 hr1 hr2 hBA O rdata wRest s hrec
    rw [Finset.mem_inter]
    constructor
    · simpa using hfib
    · simpa using hx

lemma acceptedMassWithEvent_le_sum_recordEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (ε : ℝ)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A) :
    rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε
        (LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g) ≤
      ∑ P : rt.OutsideData (U := U) D Uset A yI ×
          rt.ResampleData U Uset yI ×
          rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2,
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
          uI yI huU hyB r1 r2 hn).prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
                rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                  P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                  (rt.candidateOfParam D Uset hUset A yI hAD hDI
                    (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                  r1 r2 P.2.2 ∧
              rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
                D r1 r2 s = P.2.1)) := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
    uI yI huU hyB r1 r2 hn
  let S := LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g
  let E : Finset (rt.ExtSample U Uset yI) :=
    Finset.univ.filter (fun s => s.1 ∈ S)
  let W : rt.ExtSample U Uset yI →
      rt.OutsideData (U := U) D Uset A yI ×
        rt.ResampleData U Uset yI ×
        rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2 :=
    fun s => rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
      (A.image Subtype.val) r1 r2 s
  have h1 : rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε S ≤
      p.expect (fun s : rt.ExtSample U Uset yI =>
        if s.1 ∈ S then (1 : ℝ) else 0) := by
    unfold acceptedMassWithEvent
    apply FinProb.expect_mono
    intro s
    by_cases hs : s.1 ∈ S
    · have hle := rt.acceptedWeight_le_one (U := U) B hpos D hDI K h hphase.2.2.2.1
        yI (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s
      simp only [if_pos hs]
      simpa using hle
    · simp [hs]
  have h2 : p.expect (fun s : rt.ExtSample U Uset yI =>
        if s.1 ∈ S then (1 : ℝ) else 0) = p.prob E := by
    have h := expect_indicator_const p E (1 : ℝ)
    simpa [E, one_mul] using h
  have h3 : p.prob E =
      ∑ P, p.prob (E ∩ Finset.univ.filter (fun s => W s = P)) :=
    LeafCondition.prob_eq_sum_prob_fiber (p := p) (E := E) (W := W)
  have h4 : (∑ P, p.prob (E ∩ Finset.univ.filter (fun s => W s = P))) =
      ∑ P : rt.OutsideData (U := U) D Uset A yI ×
          rt.ResampleData U Uset yI ×
          rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2,
        p.prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
                rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                  P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                  (rt.candidateOfParam D Uset hUset A yI hAD hDI
                    (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                  r1 r2 P.2.2 ∧
              rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
                D r1 r2 s = P.2.1)) := by
    apply Finset.sum_congr rfl
    intro P _
    rcases P with ⟨O, rdata, wRest⟩
    have hfiber : (Finset.univ.filter (fun s => W s = (O, rdata, wRest))) =
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
            (A.image Subtype.val) r1 r2 s = (O, rdata, wRest)) := rfl
    rw [hfiber, ← Finset.inter_comm]
    rw [rt.fiber_inter_xAssign_eq_recordEvent (U := U) D Uset hUset A yI hAD hDI hCI
      A1 hA1 g r1 r2 h12 hr1 hr2 hBA O rdata wRest]
  calc rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε S ≤
      p.expect (fun s : rt.ExtSample U Uset yI =>
        if s.1 ∈ S then (1 : ℝ) else 0) := h1
    _ = p.prob E := h2
    _ = ∑ P, p.prob (E ∩ Finset.univ.filter (fun s => W s = P)) := h3
    _ = _ := h4

set_option maxHeartbeats 8000000 in
theorem acceptedMassWithEvent_le_sum_goodCoreRecordEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (ε : ℝ)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (hCI : A.image Subtype.val ⊆ rt.I)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hyA : yI ∈ A) :
    rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε
        (LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g) ≤
      ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P
        then (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
          uI yI huU hyB r1 r2 hn).prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
                rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                  P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                  (rt.candidateOfParam D Uset hUset A yI hAD hDI
                    (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                  r1 r2 P.2.2 ∧
              rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
                D r1 r2 s = P.2.1))
        else 0 := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
    uI yI huU hyB r1 r2 hn
  let S := LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g
  let W : rt.ExtSample U Uset yI → rt.ParamCube (U := U) D Uset A yI r1 r2 :=
    fun s => rt.recordParamOfExtSample (U := U) D Uset A yI hUset hDI
      (A.image Subtype.val) r1 r2 s
  let E : Finset (rt.ExtSample U Uset yI) :=
    Finset.univ.filter (fun s => s.1 ∈ S)
  let E' : Finset (rt.ExtSample U Uset yI) :=
    E ∩ Finset.univ.filter (fun s => rt.GoodCore B hpos hE D K h τ ε hUset
      yI hyB A hAD hDI r1 r2 g hyA (W s))
  have hsupp := hphase.2.2.2.1
  have hpoint : ∀ s : rt.ExtSample U Uset yI,
      rt.acceptedWeight B hpos D hDI K h yI
          (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s *
          (if s.1 ∈ S then 1 else 0) ≤
        if s.1 ∈ S ∧ rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI
          r1 r2 g hyA (W s) then (1 : ℝ) else 0 := by
    intro s
    by_cases hs : s.1 ∈ S
    · by_cases hAccPos : 0 < rt.acceptedWeight B hpos D hDI K h yI
          (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s
      · have hH : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset
            uI yI huU hyB := by
          by_contra hsH
          have hz : rt.acceptedWeight B hpos D hDI K h yI
              (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s = 0 := by
            unfold acceptedWeight
            simp [hsH]
          linarith
        have hG := rt.acceptedWeight_pos_implies_GoodCore B hpos hE D hDI K h δ τ c0
          hphase hUset uI yI huU hyB ε A hAD hCI A1 hA1 g r1 r2 h12 hr1 hr2 hyA
          s hH hs
        have hle := rt.acceptedWeight_le_one (U := U) B hpos D hDI K h hsupp yI
          (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s
        rw [if_pos hs, if_pos ⟨hs, hG⟩]
        simpa using hle
      · have hge := rt.acceptedWeight_nonneg (U := U) B hpos D hDI K h hsupp yI
          (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s
        have hz : rt.acceptedWeight B hpos D hDI K h yI
            (rt.acceptanceEvent B hpos hE D hDI K h τ ε hUset uI yI huU hyB) s = 0 :=
          le_antisymm (le_of_not_gt hAccPos) hge
        rw [if_pos hs, hz, zero_mul]
        split_ifs <;> norm_num
    · rw [if_neg hs]
      have hneg : ¬ (s.1 ∈ S ∧ rt.GoodCore B hpos hE D K h τ ε hUset yI hyB
          A hAD hDI r1 r2 g hyA (W s)) := fun h => hs h.1
      rw [if_neg hneg, mul_zero]
  have hExp : rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε S ≤ p.prob E' := by
    have h1 := FinProb.expect_mono (p := p) hpoint
    have h2 : p.expect (fun s : rt.ExtSample U Uset yI =>
        if s.1 ∈ S ∧ rt.GoodCore B hpos hE D K h τ ε hUset yI hyB
          A hAD hDI r1 r2 g hyA (W s) then (1 : ℝ) else 0) = p.prob E' := by
      have h := expect_indicator_const p E' (1 : ℝ)
      simpa [E', E, one_mul, Finset.mem_filter, Finset.mem_univ] using h
    simpa [acceptedMassWithEvent, S, p] using h1.trans (le_of_eq h2)
  have hprob : p.prob E' =
      ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P
        then p.prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
                rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                  P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                  (rt.candidateOfParam D Uset hUset A yI hAD hDI
                    (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                  r1 r2 P.2.2 ∧
              rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
                D r1 r2 s = P.2.1))
        else 0 := by
    have hfiber := LeafCondition.prob_eq_sum_prob_fiber (p := p) (E := E') (W := W)
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro P _
    by_cases hG : rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI
        r1 r2 g hyA P
    · rw [if_pos hG]
      rcases P with ⟨O, rdata, wRest⟩
      have hfiber_sub : (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          W s = (O, rdata, wRest))) ⊆
          Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI
              r1 r2 g hyA (W s)) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [hs]
        exact hG
      have hE' : E' ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          W s = (O, rdata, wRest)) =
          E ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            W s = (O, rdata, wRest)) := by
        dsimp only [E']
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hfiber_sub]
      rw [hE']
      dsimp only [W, E]
      rw [Finset.inter_comm]
      rw [rt.fiber_inter_xAssign_eq_recordEvent (U := U) D Uset hUset A yI hAD hDI hCI
        A1 hA1 g r1 r2 h12 hr1 hr2 hBA O rdata wRest]
    · rw [if_neg hG]
      rcases P with ⟨O, rdata, wRest⟩
      have hdisj : E' ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          W s = (O, rdata, wRest)) = ∅ := by
        apply Finset.ext
        intro s
        simp only [Finset.mem_inter, E', E, W, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hsS, hGs⟩, hWs⟩
          exact (hG (by rw [← hWs]; exact hGs)).elim
        · intro h
          exfalso
          simpa using h
      rw [hdisj]
      simp
  calc rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε S ≤ p.prob E' := hExp
    _ = _ := hprob

set_option maxHeartbeats 8000000 in
lemma extendedLaw_record_prob_eq_phaseEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A yI) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (x1 : ↥(insert yI A1 : Set ↥rt.I) → U)
    (hyA : yI ∈ A) (a : U)
    (hx1 : x1 ⟨yI, by simp⟩ = a)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (x0 : ↥rt.I → U)
    (g0 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf0 : rt.fOf hU r1 r2 g0 = f) (hb0 : rt.bOf hyB x0 = a)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
              rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1
                r1 r2 gOther ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s =
              rdata)) =
      (rt.phaseLawBlock B hpos hE D K).prob
          (rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther) *
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn x0 g0).mass rdata := by
  classical
  let F : Finset (BlockPhase (rt := rt) U D) :=
    rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther
  let S : Finset ((↥rt.I → U) ×
      ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U)) :=
    rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther
  have hf : ∀ p ∈ S, rt.fOf hU r1 r2 p.2 = f := by
    intro p hp
    have hp' : p ∈ rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1
        r1 r2 gOther := by simpa [S] using hp
    change p ∈ (rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1
      r1 r2 gOther).image (rt.projOther (U := U) D r1 r2) at hp'
    rcases Finset.mem_image.mp hp' with ⟨q, hqF, hqp⟩
    have hqE : q ∈ rt.outsidePhaseEvent D Uset hDI A yI zV f xOut wOut A1 x1 :=
      (Finset.mem_inter.mp (by
        change q ∈ rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1
          r1 r2 gOther at hqF
        exact hqF)).1
    have hg : p.2 = (fun b : rt.OtherBlockIndex D r1 r2 => q.2 b.1) := by
      have h := congrArg (fun z => z.2) hqp
      exact h.symm
    rw [hg]
    exact rt.fOf_otherBlockFamilyOfRoot_eq_of_mem_outsidePhaseEvent D Uset hU hDI A yI hAD
      zV f xOut wOut A1 x1 r1 r2 q hqE
  have hb : ∀ p ∈ S, rt.bOf (U := U) (yI := yI) hyB p.1 = a := by
    intro p hp
    have hp' : p ∈ rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1
        r1 r2 gOther := by simpa [S] using hp
    change p ∈ (rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1
      r1 r2 gOther).image (rt.projOther (U := U) D r1 r2) at hp'
    rcases Finset.mem_image.mp hp' with ⟨q, hqF, hqp⟩
    have hqE : q ∈ rt.outsidePhaseEvent D Uset hDI A yI zV f xOut wOut A1 x1 :=
      (Finset.mem_inter.mp (by
        change q ∈ rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1
          r1 r2 gOther at hqF
        exact hqF)).1
    have hx : p.1 = q.1 := by
      have h := congrArg (fun z => z.1) hqp
      exact h.symm
    rw [hx]
    exact rt.bOf_eq_of_mem_outsidePhaseEvent B hn D Uset hDI A yI zV f xOut wOut A1
      hA1 x1 hyA hyB a hx1 q hqE
  change (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn).prob
      (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈ S ∧
          rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s =
            rdata)) =
    (rt.phaseLawBlock B hpos hE D K).prob F *
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x0 g0).mass rdata
  rw [rt.extendedLaw_record_prob_factor B hpos hE D hDI K h δ τ c0 hphase hU
    uI yI huU hyB r1 r2 h12 hn S f a hf hb x0 g0 hf0 hb0 rdata]
  have hmarg :
      ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2))).prob S =
        (rt.phaseLawBlock B hpos hE D K).prob F := by
    change ((rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2))).prob
        ((rt.outsidePhaseEvent D Uset hDI A yI zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther).image
          (rt.projOther (U := U) D r1 r2)) =
      (rt.phaseLawBlock B hpos hE D K).prob
        (rt.outsidePhaseEvent D Uset hDI A yI zV f xOut wOut A1 x1 ∩
          rt.otherCBlockCond (U := U) r1 r2 gOther)
    exact
      rt.extendedLaw_marginal_prob_phaseEvent B hpos hE D hDI K h δ τ c0 hphase hU
        uI yI huU hyB A yI hAD zV f xOut wOut A1 x1 r1 r2 hr1 hr2 gOther hn
  rw [hmarg]

lemma recordEvent_prob_eq_zero_of_outsideEvent_prob_eq_zero
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A yI) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (x1 : ↥(insert yI A1 : Set ↥rt.I) → U)
    (hyA : yI ∈ A) (a : U) (hx1 : x1 ⟨yI, by simp⟩ = a)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (x0 : ↥rt.I → U)
    (g0 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf0 : rt.fOf hU r1 r2 g0 = f) (hb0 : rt.bOf hyB x0 = a)
    (rdata : rt.ResampleData U Uset yI)
    (hzero : (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A yI zV f xOut wOut) = 0) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
              rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1
                r1 r2 gOther ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s =
              rdata)) = 0 := by
  classical
  rw [rt.extendedLaw_record_prob_eq_phaseEvent B hpos hE D hDI K h δ τ c0 hphase hU
    uI yI huU hyB r1 r2 h12 hn A hAD zV f xOut wOut A1 hA1 x1 hyA a hx1 hr1 hr2 gOther
    x0 g0 hf0 hb0 rdata]
  have hP : (rt.phaseLawBlock B hpos hE D K).prob
      (rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1 r1 r2 gOther) = 0 := by
    apply le_antisymm
    · exact le_trans
        (rt.phaseLawBlock_outsidePhaseBlockEvent_prob_le B hpos hE D Uset hDI K
          A yI zV f xOut wOut A1 x1 r1 r2 gOther)
        (le_of_eq hzero)
    · exact (rt.phaseLawBlock B hpos hE D K).prob_nonneg _
  rw [hP, zero_mul]

lemma extendedKernel_mass_some_of_pos
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x)))
    (z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U) :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).mass (some z', a1, a2) =
      rt.Q B hpos hE D K h hU uI yI hyB τ
        (rt.fOf hU r1 r2 g) (rt.bOf hyB x) z' a1 a2 := by
  classical
  rw [rt.extendedKernel_eq_resamplingLaw_of_pos (D := D) (Uset := Uset) (yI := yI)
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn x g hF]
  rfl

lemma extendedKernel_mass_some_of_not_pos
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hF : ¬ 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x)))
    (z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U) :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).mass (some z', a1, a2) = 0 := by
  classical
  unfold extendedKernel
  rw [dif_neg hF]
  unfold defaultResamplingLaw
  simp

lemma extendedKernel_mass_some_eq_zero_of_not_mem_Gamma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U)
    (hz' : z' ∉ rt.Gamma B hpos hE D K h hUset yI hyB τ
      (rt.fOf hUset r1 r2 g) (rt.bOf hyB x)) :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn x g).mass (some z', a1, a2) = 0 := by
  classical
  by_cases hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hUset (rt.fOf hUset r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))
  · rw [rt.extendedKernel_mass_some_of_pos B hpos hE D hDI K h δ τ c0 hphase hUset
      uI yI huU hyB r1 r2 hn x g hF z' a1 a2]
    unfold Q
    rw [if_neg hz']
  · rw [rt.extendedKernel_mass_some_of_not_pos B hpos hE D hDI K h δ τ c0 hphase hUset
      uI yI huU hyB r1 r2 hn x g hF z' a1 a2]

lemma recordEvent_prob_eq_zero_of_not_mem_Gamma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (zV : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A yI) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (x1 : ↥(insert yI A1 : Set ↥rt.I) → U)
    (hyA : yI ∈ A) (a : U) (hx1 : x1 ⟨yI, by simp⟩ = a)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (x0 : ↥rt.I → U)
    (g0 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf0 : rt.fOf hU r1 r2 g0 = f) (hb0 : rt.bOf hyB x0 = a)
    (z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U)
    (hz' : z' ∉ rt.Gamma B hpos hE D K h hU yI hyB τ f a) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
              rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1
                r1 r2 gOther ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s =
              (some z', a1, a2))) = 0 := by
  classical
  rw [rt.extendedLaw_record_prob_eq_phaseEvent B hpos hE D hDI K h δ τ c0 hphase hU
    uI yI huU hyB r1 r2 h12 hn A hAD zV f xOut wOut A1 hA1 x1 hyA a hx1 hr1 hr2 gOther
    x0 g0 hf0 hb0 (some z', a1, a2)]
  have hz'' : z' ∉ rt.Gamma B hpos hE D K h hU yI hyB τ
      (rt.fOf hU r1 r2 g0) (rt.bOf hyB x0) := by
    simpa [hf0, hb0] using hz'
  have hK := rt.extendedKernel_mass_some_eq_zero_of_not_mem_Gamma B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 hn x0 g0 z' a1 a2 hz''
  rw [hK, mul_zero]

set_option maxHeartbeats 4000000 in
theorem recordEvent_eq_zero_of_goodCore_not_goodRef
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (ε : ℝ)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (A1 : Finset ↥rt.I) (hA1 : insert yI A1 = A)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (hyA : yI ∈ A)
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2)
    (hGC : rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P)
    (hGR : ¬ rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
              rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                (rt.candidateOfParam D Uset hUset A yI hAD hDI
                  (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                r1 r2 P.2.2 ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
              D r1 r2 s = P.2.1)) = 0 := by
  classical
  rcases P with ⟨O, rdata, wRest⟩
  rcases rdata with ⟨o, a1, a2⟩
  cases o with
  | none =>
      exact hGC.elim
  | some z' =>
      let a : U := rt.candidateYOfParam D Uset hUset A yI hAD hDI
        (A.image Subtype.val) rfl r1 r2 g O (some z', a1, a2) wRest hyA
      let x0 : ↥rt.I → U := fun _ => a
      let g0 : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U :=
        rt.defaultOtherBlockFamilyForF B hn hUset r1 r2 O.1
      have hf0 : rt.fOf hUset r1 r2 g0 = O.1 :=
        rt.fOf_defaultOtherBlockFamilyForF B hn hUset r1 r2 O.1
      have hb0 : rt.bOf hyB x0 = a := rt.bOf_const hyB a
      have hx1 : rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
          rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest ⟨yI, by simp⟩ = a :=
        rt.candidateOfParam_y_eq D Uset hUset A yI hAD hDI (A.image Subtype.val)
          rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest hyA
      by_cases hposO : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.outsideEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2)
      · have hz' : z' ∉ rt.Gamma B hpos hE D K h hUset yI hyB τ O.1 a := by
          intro hz
          exact hGR ⟨hposO, hz⟩
        exact rt.recordEvent_prob_eq_zero_of_not_mem_Gamma B hpos hE D hDI K h
          δ τ c0 hphase hUset uI yI huU hyB r1 r2 h12 hn A hAD O.2.1 O.1
          O.2.2.1 O.2.2.2 A1 hA1
          (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
            rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest) hyA a hx1 hr1 hr2 wRest
          x0 g0 hf0 hb0 z' a1 a2 hz'
      · have hzero : (rt.innerPhaseLaw B hpos hE D K).prob
            (rt.outsideEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2) = 0 :=
          le_antisymm (le_of_not_gt hposO) ((rt.innerPhaseLaw B hpos hE D K).prob_nonneg _)
        exact rt.recordEvent_prob_eq_zero_of_outsideEvent_prob_eq_zero B hpos hE D hDI K h
          δ τ c0 hphase hUset uI yI huU hyB r1 r2 h12 hn A hAD O.2.1 O.1
          O.2.2.1 O.2.2.2 A1 hA1
          (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
            rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest) hyA a hx1 hr1 hr2 wRest
          x0 g0 hf0 hb0 (some z', a1, a2) hzero

set_option maxHeartbeats 4000000 in
lemma extendedKernel_theta_le_Q0
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    {κ : ℝ} (hNr : B.IsNearRegular κ)
    (z z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U)
    (hz' : z' ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b)
    {ε : ℝ} (hε : 0 < ε)
    (hσ : ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f b)
    (hθle : rt.theta B hpos hE D K hU yI f z b ≤
      rt.theta B hpos hE D K hU yI f z' b)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf : rt.fOf hU r1 r2 g = f) (hb : rt.bOf hyB x = b) :
    (rt.theta B hpos hE D K hU yI f z b / B.nu b) *
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass (some z', a1, a2) ≤
      (κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2 *
        rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 := by
  classical
  have hF' : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x)) := by
    simpa [hf, hb] using hF
  by_cases hposF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))
  · rw [rt.extendedKernel_mass_some_of_pos
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn x g hposF]
    rw [hf, hb]
    exact rt.Q_likelihood_bound B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA f b hF hNr hn z z' a1 a2
      hz' hε hσ hθle
  · rw [rt.extendedKernel_mass_some_of_not_pos
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn x g hposF]
    have hτ : 0 < τ := hphase.1
    have hκ : 0 < κ := hNr.1
    have hR : 0 ≤ (κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2 *
        rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 := by
      have hden : 0 < 2 * τ ^ 2 * ε := by positivity
      have hcoef : 0 ≤ κ ^ 3 / (2 * τ ^ 2 * ε) :=
        div_nonneg (pow_nonneg (le_of_lt hκ) 3) (le_of_lt hden)
      have hp2 : 0 ≤ (B.p⁻¹) ^ 2 := sq_nonneg _
      exact mul_nonneg (mul_nonneg hcoef hp2)
        (rt.Q0_nonneg B hpos hE D K hU uI yI f z' a1 a2)
    simpa using hR

lemma mul_phase_kernel_le_reference
    {pF pO θν R K cQ Q0v atom pr U : ℝ} {card : ℕ}
    (hphase : pF ≤ atom * pO * θν * R)
    (hQ : θν * K ≤ cQ * Q0v)
    (hroot : R ≤ pr ^ card * U)
    (hK : 0 ≤ K) (hpO : 0 ≤ pO) (hR : 0 ≤ R)
    (hatom : 0 ≤ atom) (hcQ : 0 ≤ cQ) (hQ0 : 0 ≤ Q0v) :
    pF * K ≤ atom * cQ * pr ^ card * pO * Q0v * U := by
  calc
    pF * K ≤ (atom * pO * θν * R) * K :=
      mul_le_mul_of_nonneg_right hphase hK
    _ = atom * pO * R * (θν * K) := by ring
    _ ≤ atom * pO * R * (cQ * Q0v) := by
          exact mul_le_mul_of_nonneg_left hQ
            (mul_nonneg (mul_nonneg hatom hpO) hR)
    _ ≤ atom * pO * (pr ^ card * U) * (cQ * Q0v) := by
          have h1 : atom * pO * R ≤ atom * pO * (pr ^ card * U) :=
            mul_le_mul_of_nonneg_left hroot (mul_nonneg hatom hpO)
          exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hcQ hQ0)
    _ = atom * cQ * pr ^ card * pO * Q0v * U := by ring

lemma localEvent_subset_eventW_inter_eventXy
    (D Uset : Finset V) (hU : Uset ∈ rt.components D)
    (f : ↥(rt.Rset Uset) → U)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    rt.localEvent hU f (rt.boundaryRecord Uset yI b z) ⊆
      rt.eventW D hU f ∩ rt.eventXy yI b := by
  intro ω hω
  unfold localEvent at hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  have hW : ω ∈ rt.eventW D hU f := by
    rw [rt.eventW_eq_localW D hU f]
    simpa using hω.1
  have hB := (rt.localB_eq_boundaryRecord_iff yI hyB ω b z).mp hω.2
  have hX : ω ∈ rt.eventXy yI b := by
    unfold eventXy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hB.2
  exact Finset.mem_inter.mpr ⟨hW, hX⟩

lemma eventW_inter_eventXy_pos_of_mem_Gamma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hGamma : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b) := by
  classical
  have hΓ := hGamma
  simp only [Gamma, Finset.mem_filter, Finset.mem_univ, true_and] at hΓ
  have hposLocal : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z)) := hΓ.1
  have hsub := rt.localEvent_subset_eventW_inter_eventXy D Uset hU f yI hyB b z
  exact lt_of_lt_of_le hposLocal ((rt.innerPhaseLaw B hpos hE D K).prob_mono hsub)

set_option maxHeartbeats 12000000 in
theorem extendedLaw_record_prob_le_reference
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (hyA : yI ∈ A) (huA : uI ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (huy : rt.G.Adj uI.1 yI.1)
    (hH1std : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2std : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (A1 : Finset ↥rt.I) (hyA1 : yI ∉ A1) (hA1 : insert yI A1 = A)
    (hH1 : ((innerGraph rt).induce (insert yI A1 : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree)
    (hnoCross1 : ∀ a ∈ A1,
      ∀ b ∈ Finset.univ \ (insert yI A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (f : ↥(rt.Rset Uset) → U)
    (zV : ↥(rt.Bset Uset \ {yI.1}) → U)
    (xOut : ↥(rt.O0X D Uset A yI) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (a : U) (x1 : ↥(insert yI A1 : Set ↥rt.I) → U)
    (hx1 : x1 ⟨yI, by simp⟩ = a)
    (hposO : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A yI zV f xOut wOut))
    (hGamma : zV ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f a)
    (hC : A.image Subtype.val ∈ rt.components (rt.I \ D))
    (hCI : A.image Subtype.val ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)
    (x0 : ↥rt.I → U)
    (g0 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf0 : rt.fOf hU r1 r2 g0 = f) (hb0 : rt.bOf hyB x0 = a)
    (z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U)
    (hz' : z' ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f a)
    {ε : ℝ} (hε : 0 < ε)
    (hσ : ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f a)
    (hθle : rt.theta B hpos hE D K hU yI f zV a ≤
      rt.theta B hpos hE D K hU yI f z' a)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
              rt.outsidePhaseBlockEventImage D Uset hDI A yI zV f xOut wOut A1 x1
                r1 r2 gOther ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI) D r1 r2 s =
              (some z', a1, a2))) ≤
      (2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
          ((B.n : ℝ) * (B.avgDegree : ℝ) ^
            ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1))) *
        ((κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2) *
        (κ / B.p) ^
          (Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2)) *
        (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.outsideEvent D Uset hDI A yI zV f xOut wOut) *
        rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 *
        rt.uniformCBlockProd B D (A.image Subtype.val) r1 r2 gOther := by
  classical
  have hrec := rt.extendedLaw_record_prob_eq_phaseEvent B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 h12 hn A hAD zV f xOut wOut A1 hA1 x1 hyA a hx1
    hr1 hr2 gOther x0 g0 hf0 hb0 (some z', a1, a2)
  have hphaseB := rt.phaseLawBlock_outsideEvent_otherCBlock_bound B hpos hE D hDI K
    Uset hU A yI uI hAD hyA huU hyB hBA hnoCross A1 hyA1 hA1 hH1 hH2
    hnoCross1 f zV xOut wOut a x1 hx1 hposO h δ τ c0 hphase hGamma
    (A.image Subtype.val) rfl hC hCI r1 r2 gOther hNr hn hκ1
  have hF := rt.eventW_inter_eventXy_pos_of_mem_Gamma B hpos hE D K h hU yI hyB
    τ f a zV hGamma
  have hQ := rt.extendedKernel_theta_le_Q0 B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn huy A huA hyA hH1std hH2std hnoCross hUA hBA f a hF
    hNr zV z' a1 a2 hz' hε hσ hθle x0 g0 hf0 hb0
  have hroot := rt.otherCBlockProd_le_uniform B hpos D K
    (A.image Subtype.val) r1 r2 (rt.extendOutsideX B hn yI A1 x1) gOther hNr hn
  have hKnonneg : 0 ≤ (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU
      uI yI huU hyB r1 r2 hn x0 g0).mass (some z', a1, a2) :=
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn x0 g0).nonneg (some z', a1, a2)
  have hpO : 0 ≤ (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A yI zV f xOut wOut) :=
    (rt.innerPhaseLaw B hpos hE D K).prob_nonneg _
  have hR : 0 ≤ rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
      (rt.extendOutsideX B hn yI A1 x1) gOther :=
    rt.otherCBlockProd_nonneg B hpos D K (A.image Subtype.val) r1 r2
      (rt.extendOutsideX B hn yI A1 x1) gOther
  have hκ : 0 < κ := hNr.1
  have hτ : 0 < τ := hphase.1
  have hnpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hatom : 0 ≤ 2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
      ((B.n : ℝ) * (B.avgDegree : ℝ) ^
        ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1)) := by
    have hnum : 0 ≤ 2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) := by
      have hpow : 0 < (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) :=
        Real.rpow_pos_of_pos hκ _
      positivity
    have hpowd : 0 < (B.avgDegree : ℝ) ^
        ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1) :=
      Real.rpow_pos_of_pos hdpos _
    exact div_nonneg hnum (le_of_lt (mul_pos hnpos hpowd))
  have hcQ : 0 ≤ (κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2 := by
    have hnum : 0 ≤ κ ^ 3 := by positivity
    have hden : 0 < 2 * τ ^ 2 * ε := by positivity
    have hcoef : 0 ≤ κ ^ 3 / (2 * τ ^ 2 * ε) := div_nonneg hnum (le_of_lt hden)
    exact mul_nonneg hcoef (sq_nonneg _)
  have hQ0nonneg : 0 ≤ rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 :=
    rt.Q0_nonneg B hpos hE D K hU uI yI f z' a1 a2
  have halg := mul_phase_kernel_le_reference
    (pF := (rt.phaseLawBlock B hpos hE D K).prob
      (rt.outsidePhaseBlockEvent D Uset hDI A yI zV f xOut wOut A1 x1
        r1 r2 gOther))
    (pO := (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A yI zV f xOut wOut))
    (θν := rt.theta B hpos hE D K hU yI f zV a / B.nu a)
    (R := rt.otherCBlockProd B hpos D K (A.image Subtype.val) r1 r2
      (rt.extendOutsideX B hn yI A1 x1) gOther)
    (K := (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn x0 g0).mass (some z', a1, a2))
    (cQ := (κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2)
    (Q0v := rt.Q0 B hpos hE D K hU uI yI f z' a1 a2)
    (atom := 2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
      ((B.n : ℝ) * (B.avgDegree : ℝ) ^
        ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1)))
    (pr := κ / B.p)
    (U := rt.uniformCBlockProd B D (A.image Subtype.val) r1 r2 gOther)
    (card := Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2))
    hphaseB hQ hroot hKnonneg hpO hR hatom hcQ hQ0nonneg
  rw [hrec]
  exact halg

noncomputable def jointConstant
    (B : BipartiteHost U) (D : Finset V) (A : Finset ↥rt.I)
    (r1 r2 : ↥(rt.Rset D)) (κ τ ε : ℝ) : ℝ :=
  (2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
      ((B.n : ℝ) * (B.avgDegree : ℝ) ^
        ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1))) *
    ((κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2) *
    (κ / B.p) ^
      (Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2))

set_option maxHeartbeats 20000000 in
lemma jointConstant_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (A : Finset ↥rt.I) (r1 r2 : ↥(rt.Rset D))
    (κ τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ) :
    0 ≤ rt.jointConstant B D A r1 r2 κ τ ε := by
  classical
  unfold jointConstant
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hppos : 0 < B.p := B.p_pos hNr hn hE
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hκpos : 0 < κ := by linarith
  have hc1 : 0 ≤ 2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
      ((B.n : ℝ) * (B.avgDegree : ℝ) ^
        ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1)) := by
    have hnum : 0 ≤ 2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) := by
      have hpow : 0 < (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) :=
        Real.rpow_pos_of_pos hκpos _
      positivity
    have hpowd : 0 < (B.avgDegree : ℝ) ^
        ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1) :=
      Real.rpow_pos_of_pos hdpos _
    exact div_nonneg hnum (le_of_lt (mul_pos hnR hpowd))
  have hc2 : 0 ≤ (κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2 := by
    have hnum : 0 ≤ κ ^ 3 := by positivity
    have hden : 0 < 2 * τ ^ 2 * ε := by positivity
    have hcoef : 0 ≤ κ ^ 3 / (2 * τ ^ 2 * ε) := div_nonneg hnum (le_of_lt hden)
    exact mul_nonneg hcoef (sq_nonneg _)
  have hc3 : 0 ≤ (κ / B.p) ^
      (Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2)) :=
    (pow_pos (div_pos hκpos hppos) _).le
  exact mul_nonneg (mul_nonneg hc1 hc2) hc3

set_option maxHeartbeats 8000000 in
theorem recordEvent_le_jointConstant_of_goodCore_goodRef
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (hyA : yI ∈ A) (huA : uI ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (huy : rt.G.Adj uI.1 yI.1)
    (hH1std : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2std : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hUset hz⟩ : ↥rt.I) ∉ A)
    (A1 : Finset ↥rt.I) (hyA1 : yI ∉ A1) (hA1 : insert yI A1 = A)
    (hH1 : ((innerGraph rt).induce (insert yI A1 : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree)
    (hnoCross1 : ∀ a ∈ A1,
      ∀ b ∈ Finset.univ \ (insert yI A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hCcomp : A.image Subtype.val ∈ rt.components (rt.I \ D))
    (hCI : A.image Subtype.val ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (ε : ℝ) (hε : 0 < ε)
    (κ : ℝ) (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U))
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2)
    (hGC : rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P)
    (hGR : rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
              rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                (rt.candidateOfParam D Uset hUset A yI hAD hDI
                  (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                r1 r2 P.2.2 ∧
            rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
              D r1 r2 s = P.2.1)) ≤
      match P.2.1 with
      | (none, _, _) => 0
      | (some z', a1, a2) =>
          rt.jointConstant B D A r1 r2 κ τ ε *
            ((rt.innerPhaseLaw B hpos hE D K).prob
                (rt.outsideEvent D Uset hDI A yI P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2) *
              rt.Q0 B hpos hE D K hUset uI yI P.1.1 z' a1 a2 *
              rt.uniformCBlockProdTreeClass B D (A.image Subtype.val) r1 r2 P.2.2) := by
  classical
  rcases P with ⟨O, rdata, wRest⟩
  rcases rdata with ⟨o, a1, a2⟩
  cases o with
  | none =>
      exact hGC.elim
  | some z' =>
      obtain ⟨hΓ, hθle, hσ, hclass⟩ := hGC
      obtain ⟨hposO, hz'⟩ := hGR
      let a : U := rt.candidateYOfParam D Uset hUset A yI hAD hDI
        (A.image Subtype.val) rfl r1 r2 g O (some z', a1, a2) wRest hyA
      let x0 : ↥rt.I → U := fun _ => a
      let g0 : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U :=
        rt.defaultOtherBlockFamilyForF B hn hUset r1 r2 O.1
      have hf0 : rt.fOf hUset r1 r2 g0 = O.1 :=
        rt.fOf_defaultOtherBlockFamilyForF B hn hUset r1 r2 O.1
      have hb0 : rt.bOf hyB x0 = a := rt.bOf_const hyB a
      have hx1 : rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
          rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest ⟨yI, by simp⟩ = a :=
        rt.candidateOfParam_y_eq D Uset hUset A yI hAD hDI (A.image Subtype.val)
          rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest hyA
      have hbound := rt.extendedLaw_record_prob_le_reference B hpos hE D hDI K h
        δ τ c0 hphase hUset uI yI huU hyB A hAD hyA huA hBA huy hH1std hH2std
        hnoCross hUA A1 hyA1 hA1 hH1 hH2 hnoCross1 O.1 O.2.1 O.2.2.1 O.2.2.2
        a (rt.candidateOfParam D Uset hUset A yI hAD hDI (A.image Subtype.val)
          rfl r1 r2 A1 hA1 g O (some z', a1, a2) wRest) hx1 hposO hΓ hCcomp hCI
        r1 r2 h12 hr1 hr2 wRest x0 g0 hf0 hb0 z' a1 a2 hz' hε hσ hθle hNr hn hκ1
      have hunif := rt.uniformCBlockProd_eq_treeClass_of_classPreserving B D
        (A.image Subtype.val) r1 r2 wRest hclass
      rw [hunif] at hbound
      have hK : ((2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) /
            ((B.n : ℝ) * (B.avgDegree : ℝ) ^
              ((Fintype.card ↥(A.image Subtype.val) : ℝ) - 1))) *
          ((κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2) *
          (κ / B.p) ^
            (Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2))) =
          rt.jointConstant B D A r1 r2 κ τ ε := rfl
      rw [hK] at hbound
      rw [mul_assoc (rt.jointConstant B D A r1 r2 κ τ ε)
        ((rt.innerPhaseLaw B hpos hE D K).prob
          (rt.outsideEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2))
        (rt.Q0 B hpos hE D K hUset uI yI O.1 z' a1 a2)] at hbound
      rw [mul_assoc (rt.jointConstant B D A r1 r2 κ τ ε)
        ((rt.innerPhaseLaw B hpos hE D K).prob
            (rt.outsideEvent D Uset hDI A yI O.2.1 O.1 O.2.2.1 O.2.2.2) *
          rt.Q0 B hpos hE D K hUset uI yI O.1 z' a1 a2)
        (rt.uniformCBlockProdTreeClass B D (A.image Subtype.val) r1 r2 wRest)] at hbound
      exact hbound

lemma uniformClassMassAt_nonneg (B : BipartiteHost U) (b : Bool) (a : U) :
    0 ≤ uniformClassMassAt B b a := by
  unfold uniformClassMassAt
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · norm_num

lemma referenceResampleWeight_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (rdata : rt.ResampleData U Uset yI) :
    0 ≤ rt.referenceResampleWeight B hpos hE D K hUset uI yI f rdata := by
  rcases rdata with ⟨o, a1, a2⟩
  cases o with
  | none =>
      unfold referenceResampleWeight
      norm_num
  | some z' =>
      unfold referenceResampleWeight
      exact rt.Q0_nonneg B hpos hE D K hUset uI yI f z' a1 a2

noncomputable def referenceWeightAt
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (A : Finset ↥rt.I) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2) : ℝ :=
  (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A yI P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2) *
    rt.referenceResampleWeight B hpos hE D K hUset uI yI P.1.1 P.2.1 *
    rt.uniformCBlockProdTreeClass B D (A.image Subtype.val) r1 r2 P.2.2

lemma referenceWeightAt_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (A : Finset ↥rt.I) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2) :
    0 ≤ rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P := by
  unfold referenceWeightAt
  apply mul_nonneg
  · apply mul_nonneg
    · exact (rt.innerPhaseLaw B hpos hE D K).prob_nonneg _
    · exact rt.referenceResampleWeight_nonneg B hpos hE D K hUset uI yI P.1.1 P.2.1
  · unfold uniformCBlockProdTreeClass
    apply Finset.prod_nonneg
    intro idx _
    exact uniformClassMassAt_nonneg B _ _

set_option maxHeartbeats 2000000 in
lemma perP_rhs_eq_jointConstant_referenceWeightAt
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D))
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U)) (hyA : yI ∈ A)
    (κ : ℝ)
    (P : rt.ParamCube (U := U) D Uset A yI r1 r2)
    (hGC : rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P) :
    (match P.2.1 with
      | (none, _, _) => 0
      | (some z', a1, a2) =>
          rt.jointConstant B D A r1 r2 κ τ ε *
            ((rt.innerPhaseLaw B hpos hE D K).prob
                (rt.outsideEvent D Uset hDI A yI P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2) *
              rt.Q0 B hpos hE D K hUset uI yI P.1.1 z' a1 a2 *
              rt.uniformCBlockProdTreeClass B D (A.image Subtype.val) r1 r2 P.2.2)) =
      rt.jointConstant B D A r1 r2 κ τ ε *
        rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P := by
  classical
  rcases P with ⟨O, rdata, wRest⟩
  rcases rdata with ⟨o, a1, a2⟩
  cases o with
  | none => exact hGC.elim
  | some z' =>
      unfold referenceWeightAt referenceResampleWeight
      rfl

set_option maxHeartbeats 16000000 in
theorem jointPredictionMass_le_jointConstant
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hUset : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (hyA : yI ∈ A) (huA : uI ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (huy : rt.G.Adj uI.1 yI.1)
    (hH1std : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2std : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hUset hz⟩ : ↥rt.I) ∉ A)
    (A1 : Finset ↥rt.I) (hyA1 : yI ∉ A1) (hA1 : insert yI A1 = A)
    (hH1 : ((innerGraph rt).induce (insert yI A1 : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree)
    (hnoCross1 : ∀ a ∈ A1,
      ∀ b ∈ Finset.univ \ (insert yI A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hCcomp : A.image Subtype.val ∈ rt.components (rt.I \ D))
    (hCI : A.image Subtype.val ⊆ rt.I)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (ε : ℝ) (hε : 0 < ε)
    (κ : ℝ) (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (g : (↥rt.R → U) → (↥(A.image Subtype.val) → U)) :
    rt.jointPredictionMass B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε (A.image Subtype.val) hCI g ≤
      rt.jointConstant B D A r1 r2 κ τ ε := by
  classical
  change rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε
        (LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g) ≤
      rt.jointConstant B D A r1 r2 κ τ ε
  have h1 := rt.acceptedMassWithEvent_le_sum_goodCoreRecordEvent B hpos hE D hDI K h
    δ τ c0 hphase hUset uI yI huU hyB r1 r2 h12 hn ε A hAD hCI A1 hA1 g
    hr1 hr2 hBA hyA
  have hstep : (∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P
        then (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
          uI yI huU hyB r1 r2 hn).prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
                rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                  P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                  (rt.candidateOfParam D Uset hUset A yI hAD hDI
                    (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                  r1 r2 P.2.2 ∧
              rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
                D r1 r2 s = P.2.1))
        else 0) ≤
      ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P ∧
          rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P)
        then rt.jointConstant B D A r1 r2 κ τ ε *
          rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P
        else 0 := by
    apply Finset.sum_le_sum
    intro P _
    by_cases hGC : rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI
        r1 r2 g hyA P
    · by_cases hGR : rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI
          r1 r2 g hyA P
      · rw [if_pos hGC, if_pos ⟨hGC, hGR⟩]
        have hb := rt.recordEvent_le_jointConstant_of_goodCore_goodRef B hpos hE D
          hDI K h δ τ c0 hphase hUset uI yI huU hyB A hAD hyA huA hBA huy
          hH1std hH2std hnoCross hUA A1 hyA1 hA1 hH1 hH2 hnoCross1 hCcomp hCI
          r1 r2 h12 hr1 hr2 ε hε κ hNr hn hκ1 g P hGC hGR
        rw [rt.perP_rhs_eq_jointConstant_referenceWeightAt B hpos hE D K h τ ε
          hUset uI yI hyB A hAD hDI r1 r2 g hyA κ P hGC] at hb
        exact hb
      · rw [if_pos hGC, if_neg (fun hgre => hGR hgre.2)]
        have hz := rt.recordEvent_eq_zero_of_goodCore_not_goodRef B hpos hE D hDI K
          h δ τ c0 hphase hUset uI yI huU hyB r1 r2 h12 hn ε A hAD A1 hA1 g
          hr1 hr2 hyA P hGC hGR
        rw [hz]
    · rw [if_neg hGC, if_neg (fun hgre => hGC hgre.1)]
  have hfactor : (∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P ∧
          rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P)
        then rt.jointConstant B D A r1 r2 κ τ ε *
          rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P
        else 0) =
      rt.jointConstant B D A r1 r2 κ τ ε *
        ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
          if (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P ∧
            rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P)
          then rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P
          else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    by_cases hg : (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI
          r1 r2 g hyA P ∧ rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI
            r1 r2 g hyA P)
    · rw [if_pos hg, if_pos hg, mul_comm]
    · rw [if_neg hg, if_neg hg, mul_zero]
  have hsum_le : (∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P ∧
          rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P)
        then rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P
        else 0) ≤
      ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P := by
    apply Finset.sum_le_sum
    intro P _
    by_cases hg : (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI
          r1 r2 g hyA P ∧ rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI
            r1 r2 g hyA P)
    · rw [if_pos hg]
    · rw [if_neg hg]
      exact rt.referenceWeightAt_nonneg B hpos hE D K hUset uI yI A hDI r1 r2 P
  have href : (∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P) ≤ 1 := by
    rw [Fintype.sum_prod_type (α₁ := rt.OutsideData (U := U) D Uset A yI)
      (α₂ := rt.ResampleData U Uset yI ×
        rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2)]
    have hinner : (∑ O : rt.OutsideData (U := U) D Uset A yI,
        ∑ Q : rt.ResampleData U Uset yI ×
          rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2,
          rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 (O, Q)) =
        ∑ O : rt.OutsideData (U := U) D Uset A yI,
          ∑ rdata : rt.ResampleData U Uset yI,
            ∑ gOther : rt.OtherCBlockFamily (U := U) D (A.image Subtype.val) r1 r2,
              rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 (O, (rdata, gOther)) := by
      apply Finset.sum_congr rfl
      intro O _
      rw [Fintype.sum_prod_type]
    rw [hinner]
    exact rt.sum_reference_measure_le_one B hpos hE D K hUset A yI yI hAD hDI
      hBA uI (A.image Subtype.val) r1 r2
  have hKnonneg := rt.jointConstant_nonneg B hpos hE D A r1 r2 κ τ ε hphase.1
    hε hNr hn hκ1
  calc rt.acceptedMassWithEvent B hpos hE D hDI K h δ τ c0 hphase hUset
        uI yI huU hyB r1 r2 hn ε
        (LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI g) ≤
      ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
        if rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P
        then (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hUset
          uI yI huU hyB r1 r2 hn).prob
          (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            (s.1.1, rt.otherBlockFamilyOfRoot (U := U) D r1 r2 s.1.2) ∈
                rt.outsidePhaseBlockEventImage (U := U) D Uset hDI A yI
                  P.1.2.1 P.1.1 P.1.2.2.1 P.1.2.2.2 A1
                  (rt.candidateOfParam D Uset hUset A yI hAD hDI
                    (A.image Subtype.val) rfl r1 r2 A1 hA1 g P.1 P.2.1 P.2.2)
                  r1 r2 P.2.2 ∧
              rt.selectedDataOfExtSample (U := U) (Uset := Uset) (yI := yI)
                D r1 r2 s = P.2.1))
        else 0 := h1
    _ ≤ _ := hstep
    _ = rt.jointConstant B D A r1 r2 κ τ ε *
        ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
          if (rt.GoodCore B hpos hE D K h τ ε hUset yI hyB A hAD hDI r1 r2 g hyA P ∧
            rt.GoodRef B hpos hE D K h τ hUset yI hyB A hAD hDI r1 r2 g hyA P)
          then rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P
          else 0 := hfactor
    _ ≤ rt.jointConstant B D A r1 r2 κ τ ε *
        ∑ P : rt.ParamCube (U := U) D Uset A yI r1 r2,
          rt.referenceWeightAt B hpos hE D K hUset uI yI A hDI r1 r2 P :=
      mul_le_mul_of_nonneg_left hsum_le hKnonneg
    _ ≤ rt.jointConstant B D A r1 r2 κ τ ε * 1 :=
      mul_le_mul_of_nonneg_left href hKnonneg
    _ = rt.jointConstant B D A r1 r2 κ τ ε := mul_one _

end LeafRootedTree

end LeafCondition
