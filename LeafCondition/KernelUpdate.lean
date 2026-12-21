import LeafCondition.PhaseUpdate
import Mathlib

/-!
# Kernel update: combinatorial preparation

This file starts the formalisation of the general kernel update (Lemma 3.11).
The first step is the refinement of components when passing from `D` to a
subset `D'`, and the resulting statement that an old root block meeting the
new root set is contained in it.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

section ProductMarginal

/-- Split a dependent product according to a decidable predicate. -/
noncomputable def piSplitPred {ι : Type*} {X : ι → Type*}
    (P : ι → Prop) [DecidablePred P] :
    (∀ i, X i) ≃
      (∀ i : {i : ι // P i}, X i.1) × (∀ i : {i : ι // ¬ P i}, X i.1) where
  toFun x := (fun s => x s.1, fun t => x t.1)
  invFun yz i := if h : P i then yz.1 ⟨i, h⟩ else yz.2 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : P i <;> simp [h]
  right_inv yz := by
    rcases yz with ⟨y, z⟩
    apply Prod.ext
    · funext s
      simp [s.2]
    · funext t
      simp [t.2]

lemma pi_mass_piSplitPred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, FinProb (X i)) (P : ι → Prop) [DecidablePred P]
    (y : ∀ i : {i : ι // P i}, X i.1)
    (z : ∀ i : {i : ι // ¬ P i}, X i.1) :
    (FinProb.pi p).mass ((piSplitPred (X := X) P).symm (y, z)) =
      (FinProb.pi (fun i : {i : ι // P i} => p i.1)).mass y *
        (FinProb.pi (fun i : {i : ι // ¬ P i} => p i.1)).mass z := by
  classical
  simp only [FinProb.pi_apply, piSplitPred, Equiv.symm_mk, Equiv.coe_fn_mk]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ)
    (fun i => P i)
    (fun i => (p i).mass (if h : P i then y ⟨i, h⟩ else z ⟨i, h⟩))]
  have hP : Finset.prod (Finset.univ.filter (fun i => P i))
      (fun i => (p i).mass (if h : P i then y ⟨i, h⟩ else z ⟨i, h⟩)) =
      ∏ i : {i : ι // P i}, (p i.1).mass (y i) := by
    rw [Finset.prod_subtype (p := P) (Finset.univ.filter (fun i => P i))
      (by intro x; simp)
      (fun i => (p i).mass (if h : P i then y ⟨i, h⟩ else z ⟨i, h⟩))]
    apply Finset.prod_congr rfl
    intro i _
    simp [i.2]
  have hNotP : Finset.prod (Finset.univ.filter (fun i => ¬ P i))
      (fun i => (p i).mass (if h : P i then y ⟨i, h⟩ else z ⟨i, h⟩)) =
      ∏ i : {i : ι // ¬ P i}, (p i.1).mass (z i) := by
    rw [Finset.prod_subtype (p := fun i => ¬ P i)
      (Finset.univ.filter (fun i => ¬ P i))
      (by intro x; simp)
      (fun i => (p i).mass (if h : P i then y ⟨i, h⟩ else z ⟨i, h⟩))]
    apply Finset.prod_congr rfl
    intro i _
    simp [i.2]
  rw [hP, hNotP]

/-- The marginal of a product distribution over a subset of coordinates is
the product of the corresponding marginals. -/
lemma pi_map_pred {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p : ∀ i, FinProb (X i)) (P : ι → Prop)
    [DecidablePred P] {β : Type*} [Fintype β] [DecidableEq β]
    (g : (∀ s : {i : ι // P i}, X s.1) → β) :
    (FinProb.pi p).map (fun x => g (fun s : {i : ι // P i} => x s.1)) =
      (FinProb.pi (fun s : {i : ι // P i} => p s.1)).map g := by
  classical
  apply FinProb.ext_mass
  funext b
  rw [FinProb.map_apply, FinProb.map_apply]
  let e := piSplitPred (X := X) P
  have hsum : (∑ x : ∀ i, X i,
      if g (fun s : {i : ι // P i} => x s.1) = b then
        (FinProb.pi p).mass x else 0) =
      ∑ yz : (∀ s : {i : ι // P i}, X s.1) × (∀ t : {i : ι // ¬ P i}, X t.1),
        if g yz.1 = b then (FinProb.pi p).mass (e.symm yz) else 0 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    have hx1 : (e x).1 = (fun s : {i : ι // P i} => x s.1) := rfl
    have hx2 : e.symm (e x) = x := e.symm_apply_apply x
    rw [hx1, hx2]
  rw [hsum, Fintype.sum_prod_type]
  have hterm : ∀ y : (∀ s : {i : ι // P i}, X s.1),
      (∑ z : (∀ t : {i : ι // ¬ P i}, X t.1),
        if g y = b then (FinProb.pi p).mass (e.symm (y, z)) else 0) =
      if g y = b then
        (FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y else 0 := by
    intro y
    by_cases hg : g y = b
    · rw [if_pos hg]
      have hz : ∀ z : (∀ t : {i : ι // ¬ P i}, X t.1),
          (FinProb.pi p).mass (e.symm (y, z)) =
            (FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
              (FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).mass z := by
        intro z
        exact pi_mass_piSplitPred p P y z
      simp_rw [hz]
      simp only [hg, if_true]
      rw [← Finset.mul_sum]
      have hsumz : (∑ z : (∀ t : {i : ι // ¬ P i}, X t.1),
          (FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).mass z) = 1 :=
        (FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).sum_mass
      rw [hsumz]
      ring
    · rw [if_neg hg]
      simp [hg]
  simp_rw [hterm]

lemma pi_map_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    (p : ∀ i, FinProb (X i)) (e : ∀ i, X i ≃ Y i) :
    (FinProb.pi p).map (fun x i => e i (x i)) =
      FinProb.pi (fun i => (p i).map (e i)) := by
  classical
  apply FinProb.ext_mass
  funext y
  rw [FinProb.map_apply]
  let x0 : ∀ i, X i := fun i => (e i).symm (y i)
  have hx0_eq : (fun x : ∀ i, X i => fun i => e i (x i)) x0 = y := by
    funext i
    exact (e i).apply_symm_apply (y i)
  have hsum : (∑ x : ∀ i, X i,
      if (fun x : ∀ i, X i => fun i => e i (x i)) x = y then
        (FinProb.pi p).mass x else 0) =
      (FinProb.pi p).mass x0 := by
    rw [Finset.sum_eq_single x0]
    · simp [hx0_eq]
    · intro x _ hx
      have hne : (fun x : ∀ i, X i => fun i => e i (x i)) x ≠ y := by
        intro h
        apply hx
        funext i
        have hi : e i (x i) = y i := congrFun h i
        have hx0 : e i (x0 i) = y i := by
          simp [x0]
        exact (e i).injective (hi.trans hx0.symm)
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ x0)).elim
  rw [hsum]
  simp only [FinProb.pi_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact (FinProb.map_equiv_mass (p i) (e i) (y i)).symm

lemma pi_map_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)]
    (p : ∀ i, FinProb (X i)) (g : ∀ i, X i → Y i) :
    (FinProb.pi p).map (fun x i => g i (x i)) =
      FinProb.pi (fun i => (p i).map (g i)) := by
  classical
  apply FinProb.ext_mass
  funext y
  rw [FinProb.map_apply]
  have hterm : ∀ x : ∀ i, X i,
      (if (fun x : ∀ i, X i => fun i => g i (x i)) x = y then
        (FinProb.pi p).mass x else 0) =
      ∏ i, (if g i (x i) = y i then (p i).mass (x i) else 0) := by
    intro x
    by_cases hx : (fun x : ∀ i, X i => fun i => g i (x i)) x = y
    · have hxi : ∀ i, g i (x i) = y i := fun i => congrFun hx i
      simp [hx, hxi, FinProb.pi_apply]
    · have hx' : ¬ ∀ i, g i (x i) = y i := by
        intro h
        apply hx
        funext i
        exact h i
      obtain ⟨i, hi⟩ := not_forall.mp hx'
      have hzero : (∏ i, (if g i (x i) = y i then (p i).mass (x i) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hx, hzero]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : ι) (x : X i) =>
    if g i x = y i then (p i).mass x else 0)]
  simp only [FinProb.pi_apply, FinProb.map_apply]

lemma pi_partition {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : ∀ i, FinProb (X i)) (f : ι → κ) :
    (FinProb.pi p).map (fun x (k : κ) (i : {i : ι // f i = k}) => x i.1) =
      FinProb.pi (fun k => FinProb.pi (fun i : {i : ι // f i = k} => p i.1)) := by
  classical
  apply FinProb.ext_mass
  funext y
  rw [FinProb.map_apply]
  let x0 : ∀ i, X i := fun i => y (f i) ⟨i, rfl⟩
  have hx0_eq : (fun x (k : κ) (i : {i : ι // f i = k}) => x i.1) x0 = y := by
    funext k i
    rcases i with ⟨i, hi⟩
    cases hi
    rfl
  have hsum : (∑ x : ∀ i, X i,
      if (fun x (k : κ) (i : {i : ι // f i = k}) => x i.1) x = y then
        (FinProb.pi p).mass x else 0) = (FinProb.pi p).mass x0 := by
    rw [Finset.sum_eq_single x0]
    · simp [hx0_eq]
    · intro x _ hx
      have hne : (fun x (k : κ) (i : {i : ι // f i = k}) => x i.1) x ≠ y := by
        intro h
        apply hx
        funext i
        exact congrFun (congrFun h (f i)) ⟨i, rfl⟩
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ x0)).elim
  rw [hsum]
  simp only [FinProb.pi_apply]
  let e : ι ≃ (Σ k : κ, {i : ι // f i = k}) :=
    { toFun := fun i => ⟨f i, ⟨i, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun i => rfl
      right_inv := fun s => by
        rcases s with ⟨k, i⟩
        cases i with
        | mk i hi =>
          cases hi
          rfl }
  let g : (Σ k : κ, {i : ι // f i = k}) → ℝ :=
    fun s => (p s.2.1).mass (y s.1 s.2)
  have hprod : (∏ i : ι, (p i).mass (x0 i)) =
      ∏ s : (Σ k : κ, {i : ι // f i = k}), g s := by
    apply Fintype.prod_equiv e
    intro i
    rfl
  rw [hprod]
  rw [Fintype.prod_sigma]

lemma pi_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p q : ∀ i, FinProb (X i))
    (h : ∀ i, p i = q i) :
    FinProb.pi p = FinProb.pi q := by
  have hp : p = q := funext h
  rw [hp]

end ProductMarginal

section KernelUpdate

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- Restrict a root record to `Rset J`. -/
def restrictRset (J : Finset V) (w : ↥rt.R → U) : ↥(rt.Rset J) → U :=
  fun r => w ⟨r.1, rt.Rset_subset_R J r.2⟩

/-- Every component of `T[I \ D]` is contained in a unique component of
`T[I \ D']` when `D' ⊆ D`. -/
lemma component_refines_of_subset {D D' : Finset V} (hD' : D' ⊆ D)
    {U J : Finset V} (hU : U ∈ rt.components D) (hJ : J ∈ rt.components D')
    (hinter : (U ∩ J).Nonempty) : U ⊆ J := by
  obtain ⟨u, hu⟩ := hinter
  have huU : u ∈ U := (Finset.mem_inter.mp hu).1
  have huJ : u ∈ J := (Finset.mem_inter.mp hu).2
  intro w hwU
  obtain ⟨p, hpU⟩ := rt.exists_walk_of_component hU huU hwU
  have hp : ∀ x ∈ p.support, x ∈ rt.I \ D' := by
    intro x hx
    have hxU : x ∈ U := hpU x hx
    have hxID : x ∈ rt.I \ D := rt.component_subset_I_sdiff hU hxU
    have hxI : x ∈ rt.I := (Finset.mem_sdiff.mp hxID).1
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hxID).2
    refine Finset.mem_sdiff.mpr ⟨hxI, ?_⟩
    intro hxD'
    exact hxD (hD' hxD')
  exact rt.mem_of_walk_support hJ huJ hp

/-- If an old component root set meets a new component root set, then the old
component is contained in the new one. -/
lemma component_subset_of_Rset_inter {D D' U J : Finset V} (hD' : D' ⊆ D)
    (hU : U ∈ rt.components D) (hJ : J ∈ rt.components D')
    (hinter : (rt.Rset U ∩ rt.Rset J).Nonempty) :
    U ⊆ J := by
  obtain ⟨r, hr⟩ := hinter
  have hrU : r ∈ rt.Rset U := (Finset.mem_inter.mp hr).1
  have hrJ : r ∈ rt.Rset J := (Finset.mem_inter.mp hr).2
  obtain ⟨hR, v, hvU, hvr⟩ := rt.mem_Rset.mp hrU
  obtain ⟨hRj, w, hwJ, hwr⟩ := rt.mem_Rset.mp hrJ
  let rr : ↥rt.R := ⟨r, hR⟩
  have hv_eq : v = (rt.rootParent rr).1 := rt.eq_rootParent_of_adj hvr.symm
  have hw_eq : w = (rt.rootParent rr).1 := rt.eq_rootParent_of_adj hwr.symm
  have hvw : v = w := hv_eq.trans hw_eq.symm
  have hnonempty : (U ∩ J).Nonempty := by
    refine ⟨v, Finset.mem_inter.mpr ⟨hvU, ?_⟩⟩
    rw [hvw]
    exact hwJ
  exact rt.component_refines_of_subset hD' hU hJ hnonempty

/-- If an old component root set meets a new component root set, then the old
component and its root set are contained in the new ones. -/
lemma component_Rset_subset_of_inter {D D' U J : Finset V} (hD' : D' ⊆ D)
    (hU : U ∈ rt.components D) (hJ : J ∈ rt.components D')
    (hinter : (rt.Rset U ∩ rt.Rset J).Nonempty) :
    rt.Rset U ⊆ rt.Rset J :=
  rt.Rset_mono (rt.component_subset_of_Rset_inter hD' hU hJ hinter)

/-- Any old root block containing a root of `Rset J` is entirely contained in
`Rset J`. -/
lemma oldBlock_subset_Rset_of_mem {D D' J : Finset V} (hD' : D' ⊆ D)
    (hJ : J ∈ rt.components D') (b : rt.BlockIndex D) {r w : ↥rt.R}
    (hr : r ∈ rt.rootBlockIndex D b) (hw : w ∈ rt.rootBlockIndex D b)
    (hrJ : r.1 ∈ rt.Rset J) : w.1 ∈ rt.Rset J := by
  cases b with
  | inl U =>
    have hU : U.1 ∈ rt.components D := U.2
    have hrU : r.1 ∈ rt.Rset U.1 :=
      (rt.mem_rootBlockIndex_inl D U r).mp hr
    have hwU : w.1 ∈ rt.Rset U.1 :=
      (rt.mem_rootBlockIndex_inl D U w).mp hw
    have hinter : (rt.Rset U.1 ∩ rt.Rset J).Nonempty :=
      ⟨r.1, Finset.mem_inter.mpr ⟨hrU, hrJ⟩⟩
    exact rt.component_Rset_subset_of_inter hD' hU hJ hinter hwU
  | inr r0 =>
    have hr' : r = ⟨r0.1, rt.Rset_subset_R D r0.2⟩ :=
      (rt.mem_rootBlockIndex_inr D r0 r).mp hr
    have hw' : w = ⟨r0.1, rt.Rset_subset_R D r0.2⟩ :=
      (rt.mem_rootBlockIndex_inr D r0 w).mp hw
    have hrw : r = w := hr'.trans hw'.symm
    rw [hrw] at hrJ
    exact hrJ

/-- Any old root block containing a root of `Rset (I \ D')` is entirely contained
in `Rset (I \ D')`. -/
lemma oldBlock_subset_Rset_sdiff_of_mem {D D' : Finset V} (hD' : D' ⊆ D)
    (b : rt.BlockIndex D) {r w : ↥rt.R}
    (hr : r ∈ rt.rootBlockIndex D b) (hw : w ∈ rt.rootBlockIndex D b)
    (hrR : r.1 ∈ rt.Rset (rt.I \ D')) :
    w.1 ∈ rt.Rset (rt.I \ D') := by
  classical
  have hr' : r.1 ∈ (rt.components D').biUnion (fun J => rt.Rset J) := by
    rw [← rt.Rset_sdiff_eq_biUnion_components D']
    exact hrR
  obtain ⟨J, hJ, hrJ⟩ := Finset.mem_biUnion.mp hr'
  have hwJ : w.1 ∈ rt.Rset J :=
    rt.oldBlock_subset_Rset_of_mem hD' hJ b hr hw hrJ
  exact rt.Rset_mono (rt.component_subset_I_sdiff hJ) hwJ

/-- The old root blocks that are contained in a root set `R`. -/
noncomputable def oldBlocksContainedIn (D : Finset V) (R : Finset (↥rt.R)) :
    Finset (rt.BlockIndex D) :=
  Finset.univ.filter (fun b : rt.BlockIndex D =>
    ∀ w ∈ rt.rootBlockIndex D b, w ∈ R)

lemma mem_oldBlocksContainedIn (D : Finset V) (R : Finset (↥rt.R))
    (b : rt.BlockIndex D) :
    b ∈ rt.oldBlocksContainedIn D R ↔
      ∀ w ∈ rt.rootBlockIndex D b, w ∈ R := by
  simp [oldBlocksContainedIn]

/-- Every old block is nonempty when every inner vertex has a root neighbour. -/
lemma oldBlock_nonempty {D : Finset V} (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (b : rt.BlockIndex D) : (rt.rootBlockIndex D b).Nonempty := by
  classical
  cases b with
  | inl U =>
    obtain ⟨v, hvU⟩ := rt.component_nonempty U.2
    have hvI : v ∈ rt.I := rt.component_subset_I U.2 hvU
    have hdR : 0 < rt.dR v := hDR v hvI
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hdR
    obtain ⟨hvr, hrR⟩ := mem_nbrsIn.mp hr
    refine ⟨⟨r, hrR⟩, ?_⟩
    rw [rt.mem_rootBlockIndex_inl]
    rw [rt.mem_Rset]
    exact ⟨hrR, v, hvU, hvr⟩
  | inr r =>
    exact ⟨⟨r.1, rt.Rset_subset_R D r.2⟩,
      (rt.mem_rootBlockIndex_inr D r ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl⟩

/-- The old blocks contained in the root sets of distinct new components are
disjoint. -/
lemma oldBlocksContainedIn_disjoint {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) {J1 J2 : Finset V}
    (h1 : J1 ∈ rt.components D') (h2 : J2 ∈ rt.components D') (hne : J1 ≠ J2) :
    Disjoint (rt.oldBlocksContainedIn D (rt.rootBlock J1))
      (rt.oldBlocksContainedIn D (rt.rootBlock J2)) := by
  classical
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  have hmem1 : ∀ w ∈ rt.rootBlockIndex D b, w ∈ rt.rootBlock J1 :=
    (rt.mem_oldBlocksContainedIn D (rt.rootBlock J1) b).mp hb1
  have hmem2 : ∀ w ∈ rt.rootBlockIndex D b, w ∈ rt.rootBlock J2 :=
    (rt.mem_oldBlocksContainedIn D (rt.rootBlock J2) b).mp hb2
  obtain ⟨w, hw⟩ := rt.oldBlock_nonempty hDR b
  have hw1 : w.1 ∈ rt.Rset J1 := (rt.mem_rootBlock).mp (hmem1 w hw)
  have hw2 : w.1 ∈ rt.Rset J2 := (rt.mem_rootBlock).mp (hmem2 w hw)
  exact (Finset.disjoint_left.mp (rt.Rset_disjoint_of_components h1 h2 hne)) hw1 hw2

/-- Old blocks contained in `RootBlock J` are also contained in `RootBlock R`
whenever `J ⊆ R`. -/
lemma oldBlocksContainedIn_mono_rootBlock {D J R : Finset V} (hsub : J ⊆ R)
    (b : rt.BlockIndex D)
    (hb : b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J)) :
    b ∈ rt.oldBlocksContainedIn D (rt.rootBlock R) := by
  rw [rt.mem_oldBlocksContainedIn] at hb ⊢
  intro w hw
  exact (rt.mem_rootBlock).mpr
    (rt.Rset_mono hsub ((rt.mem_rootBlock).mp (hb w hw)))

/-- The old blocks contained in `Rset (I \ D')` are exactly the disjoint union
of the old blocks contained in the root sets of the components of `D'`. -/
lemma oldBlocksContainedIn_biUnion_components {D D' : Finset V} (hD' : D' ⊆ D) :
    (rt.components D').biUnion
        (fun J => rt.oldBlocksContainedIn D (rt.rootBlock J))
      = rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) := by
  classical
  ext b
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨J, hJ, hbJ⟩ := h
    have hbJ' : ∀ w ∈ rt.rootBlockIndex D b, w ∈ rt.rootBlock J :=
      (rt.mem_oldBlocksContainedIn D (rt.rootBlock J) b).mp hbJ
    refine (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) b).mpr ?_
    intro w hw
    have hwJ : w ∈ rt.rootBlock J := hbJ' w hw
    have hwR : w.1 ∈ rt.Rset J := (rt.mem_rootBlock).mp hwJ
    have hJsub : J ⊆ rt.I \ D' := rt.component_subset_I_sdiff hJ
    exact (rt.mem_rootBlock).mpr (rt.Rset_mono hJsub hwR)
  · intro hb
    have hb' : ∀ w ∈ rt.rootBlockIndex D b, w ∈ rt.rootBlock (rt.I \ D') :=
      (rt.mem_oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) b).mp hb
    cases b with
    | inl U =>
      have hU : U.1 ∈ rt.components D := U.2
      obtain ⟨v, hvU⟩ := rt.component_nonempty U.2
      have hvID : v ∈ rt.I \ D := rt.component_subset_I_sdiff hU hvU
      have hvID' : v ∈ rt.I \ D' :=
        Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hvID).1,
            fun hD'v => (Finset.mem_sdiff.mp hvID).2 (hD' hD'v)⟩
      obtain ⟨J, hJ, hvJ⟩ := rt.exists_component_mem (D := D') hvID'
      have hUsubJ : U.1 ⊆ J := rt.component_refines_of_subset hD' hU hJ
        ⟨v, Finset.mem_inter.mpr ⟨hvU, hvJ⟩⟩
      refine ⟨J, hJ, ?_⟩
      refine (rt.mem_oldBlocksContainedIn D (rt.rootBlock J) (Sum.inl U)).mpr ?_
      intro w hw
      have hwU : w.1 ∈ rt.Rset U.1 := (rt.mem_rootBlockIndex_inl D U w).mp hw
      obtain ⟨hR, u, huU, huw⟩ := rt.mem_Rset.mp hwU
      exact (rt.mem_rootBlock).mpr (rt.mem_Rset.mpr ⟨hR, u, hUsubJ huU, huw⟩)
    | inr r =>
      let w0 : ↥rt.R := ⟨r.1, rt.Rset_subset_R D r.2⟩
      have hw0 : w0 ∈ rt.rootBlockIndex D (Sum.inr r) :=
        (rt.mem_rootBlockIndex_inr D r w0).mpr rfl
      have hrID' : w0.1 ∈ rt.Rset (rt.I \ D') :=
        (rt.mem_rootBlock).mp (hb' w0 hw0)
      have hparentID' : (rt.rootParent w0).1 ∈ rt.I \ D' :=
        rt.rootParent_mem_of_mem_Rset hrID'
      obtain ⟨J, hJ, hpJ⟩ := rt.exists_component_mem (D := D') hparentID'
      refine ⟨J, hJ, ?_⟩
      refine (rt.mem_oldBlocksContainedIn D (rt.rootBlock J) (Sum.inr r)).mpr ?_
      intro w hw
      have hw_eq : w = w0 := (rt.mem_rootBlockIndex_inr D r w).mp hw
      rw [hw_eq]
      exact (rt.mem_rootBlock).mpr
        (rt.mem_Rset.mpr ⟨w0.2, (rt.rootParent w0).1, hpJ,
          (rt.rootParent_adj (r := w0)).symm⟩)

/-- A product over the old blocks inside `RootBlock(I \ D')` factors over the
components of `D'`. -/
lemma prod_oldBlocksContainedIn_eq_prod_components {D D' : Finset V}
    (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (p : rt.BlockIndex D → ℝ) :
    (∏ b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')), p b) =
      ∏ J ∈ rt.components D',
        ∏ b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J), p b := by
  rw [← rt.oldBlocksContainedIn_biUnion_components hD']
  apply Finset.prod_biUnion
  intro J1 hJ1 J2 hJ2 hne
  exact rt.oldBlocksContainedIn_disjoint hD' hDR hJ1 hJ2 hne

/-- The restriction of the old root record to `Rset (I \ D')` depends only on
the old blocks inside `RootBlock (I \ D')`. -/
lemma restrict_blockEquiv_symm_congr_union {D D' : Finset V} (hD' : D' ⊆ D)
    {z z' : ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)}
    (hzz' : ∀ b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')),
      z b = z' b) :
    rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) =
      rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z') := by
  classical
  funext r
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ D') r.2⟩
  let b0 : rt.BlockIndex D :=
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hmem0 : rRoot ∈ rt.rootBlockIndex D b0 :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hb0 : b0 ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) := by
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    rw [rt.mem_rootBlock]
    exact rt.oldBlock_subset_Rset_sdiff_of_mem hD' b0 hmem0 hw r.2
  have hL : rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) r =
      z b0 ⟨rRoot, hmem0⟩ := by
    change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z) rRoot = _
    rw [LeafCondition.blockEquiv_symm_apply]
  have hR : rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z') r =
      z' b0 ⟨rRoot, hmem0⟩ := by
    change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z') rRoot = _
    rw [LeafCondition.blockEquiv_symm_apply]
  rw [hL, hR]
  exact congrFun (hzz' b0 hb0) ⟨rRoot, hmem0⟩

/-- The part of `Rset (I \ D)` belonging to a component `J`. -/
noncomputable def componentRsetBlock (D : Finset V) (J : ↥(rt.components D)) :
    Finset ↥(rt.Rset (rt.I \ D)) :=
  Finset.univ.filter (fun r : ↥(rt.Rset (rt.I \ D)) => r.1 ∈ rt.Rset J.1)

lemma mem_componentRsetBlock (D : Finset V) (J : ↥(rt.components D))
    (r : ↥(rt.Rset (rt.I \ D))) :
    r ∈ rt.componentRsetBlock D J ↔ r.1 ∈ rt.Rset J.1 := by
  simp [componentRsetBlock]

lemma exists_unique_componentRsetBlock (D : Finset V)
    (r : ↥(rt.Rset (rt.I \ D))) :
    ∃! J : ↥(rt.components D), r ∈ rt.componentRsetBlock D J := by
  classical
  have hr' : r.1 ∈ (rt.components D).biUnion (fun J => rt.Rset J) := by
    rw [← rt.Rset_sdiff_eq_biUnion_components D]
    exact r.2
  obtain ⟨J, hJ, hrJ⟩ := Finset.mem_biUnion.mp hr'
  refine ⟨⟨J, hJ⟩, ?_, ?_⟩
  · exact (rt.mem_componentRsetBlock D ⟨J, hJ⟩ r).mpr hrJ
  · intro J' hJ'
    have hrJ' : r.1 ∈ rt.Rset J'.1 :=
      (rt.mem_componentRsetBlock D J' r).mp hJ'
    by_contra hne
    have hne' : J'.1 ≠ J := fun h => hne (Subtype.ext h)
    exact (Finset.disjoint_left.mp (rt.Rset_disjoint_of_components J'.2 hJ hne')) hrJ' hrJ

/-- Functions on `Rset (I \ D)` split into families of functions on the root
sets of the components of `T[I \ D]`. -/
noncomputable def componentRsetEquiv (D : Finset V) :
    (↥(rt.Rset (rt.I \ D)) → U) ≃
      ∀ J : ↥(rt.components D),
        (↥(rt.componentRsetBlock D J) → U) :=
  LeafCondition.blockEquiv (rt.componentRsetBlock D)
    (rt.exists_unique_componentRsetBlock D)

noncomputable def componentRsetBlockEquiv (D : Finset V)
    (J : ↥(rt.components D)) :
    ↥(rt.componentRsetBlock D J) ≃ ↥(rt.Rset J.1) where
  toFun r := ⟨r.1.1, (rt.mem_componentRsetBlock D J r.1).mp r.2⟩
  invFun v :=
    ⟨⟨v.1, rt.Rset_mono (rt.component_subset_I_sdiff J.2) v.2⟩, by
      exact (rt.mem_componentRsetBlock D J
        ⟨v.1, rt.Rset_mono (rt.component_subset_I_sdiff J.2) v.2⟩).mpr v.2⟩
  left_inv r := Subtype.ext (Subtype.ext rfl)
  right_inv v := Subtype.ext rfl

/-- Functions on `Rset (I \ D)` split into families of functions on the root
sets `Rset J`. -/
noncomputable def componentRsetEquivRset (D : Finset V) :
    (↥(rt.Rset (rt.I \ D)) → U) ≃
      ∀ J : ↥(rt.components D), (↥(rt.Rset J.1) → U) :=
  (rt.componentRsetEquiv D).trans
    (Equiv.piCongrRight (fun J : ↥(rt.components D) =>
      Equiv.arrowCongr (rt.componentRsetBlockEquiv D J) (Equiv.refl U)))

/-- Assemble a family of functions on the component root blocks into a
function on `Rset (I \ D)`. -/
noncomputable def componentBlockFamilyMap (D : Finset V)
    (y : ∀ J : ↥(rt.components D), (↥(rt.rootBlock J.1) → U)) :
    (↥(rt.Rset (rt.I \ D)) → U) :=
  (rt.componentRsetEquivRset D).symm
    (fun J : ↥(rt.components D) =>
      (rt.rootBlockFunEquiv J.1).symm (y J))

/-- Whether a block index is a component block (`inl`). -/
def isComponentBlock {D : Finset V} : rt.BlockIndex D → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

instance isComponentBlockDecidable {D : Finset V} (b : rt.BlockIndex D) :
    Decidable (rt.isComponentBlock b) := by
  cases b with
  | inl J => exact isTrue trivial
  | inr r => exact isFalse (fun h => h)

/-- Reindex a family on component blocks to the `inl` block indices. -/
noncomputable def inlBlockFamilyInv (D : Finset V)
    (y : ∀ J : ↥(rt.components D), (↥(rt.rootBlockIndex D (Sum.inl J)) → U))
    (b : {b : rt.BlockIndex D // rt.isComponentBlock b}) :
    (↥(rt.rootBlockIndex D b.1) → U) :=
  match b with
  | ⟨Sum.inl J, _⟩ => y J
  | ⟨Sum.inr r, hb⟩ => False.elim hb

/-- The component indices are equivalent to the `inl` block indices. -/
noncomputable def inlBlockIndexEquiv (D : Finset V) :
    ↥(rt.components D) ≃
      { b : rt.BlockIndex D // rt.isComponentBlock b } where
  toFun J := ⟨Sum.inl J, trivial⟩
  invFun b := by
    rcases b with ⟨b, hb⟩
    cases b with
    | inl J => exact J
    | inr r => exact hb.elim
  left_inv J := rfl
  right_inv b := by
    rcases b with ⟨b, hb⟩
    cases b with
    | inl J =>
      apply Subtype.ext
      rfl
    | inr r => exact hb.elim

lemma rootBlockIndex_inlBlockIndexEquiv (D : Finset V)
    (J : ↥(rt.components D)) :
    ↥(rt.rootBlockIndex D (rt.inlBlockIndexEquiv D J).1) =
      ↥(rt.rootBlock J.1) :=
  rfl

lemma pi_inlBlockIndex (D : Finset V)
    (q : ∀ b : rt.BlockIndex D, FinProb (↥(rt.rootBlockIndex D b) → U)) :
    (FinProb.pi (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
        q b.1)).map
        (fun x (J : ↥(rt.components D)) =>
          (rt.rootBlockIndex_inlBlockIndexEquiv D J) ▸
            x (rt.inlBlockIndexEquiv D J)) =
      FinProb.pi (fun J : ↥(rt.components D) => q (Sum.inl J)) := by
  classical
  let e := rt.inlBlockIndexEquiv D
  apply FinProb.ext_mass
  funext y
  rw [FinProb.map_apply]
  let x0 : ∀ b : {b : rt.BlockIndex D // rt.isComponentBlock b},
      (↥(rt.rootBlockIndex D b.1) → U) := rt.inlBlockFamilyInv D y
  have hx0_eq : (fun x (J : ↥(rt.components D)) =>
      (rt.rootBlockIndex_inlBlockIndexEquiv D J) ▸ x (e J)) x0 = y := by
    funext J
    rfl
  have hsum : (∑ x : (∀ b : {b : rt.BlockIndex D // rt.isComponentBlock b},
          (↥(rt.rootBlockIndex D b.1) → U)),
      if (fun x (J : ↥(rt.components D)) =>
          (rt.rootBlockIndex_inlBlockIndexEquiv D J) ▸ x (e J)) x = y then
        (FinProb.pi (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
          q b.1)).mass x
      else 0) =
      (FinProb.pi (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
        q b.1)).mass x0 := by
    rw [Finset.sum_eq_single x0]
    · simp [hx0_eq]
    · intro x _ hx
      have hne : (fun x (J : ↥(rt.components D)) =>
          (rt.rootBlockIndex_inlBlockIndexEquiv D J) ▸ x (e J)) x ≠ y := by
        intro h
        apply hx
        funext b
        rcases b with ⟨b, hb⟩
        cases b with
        | inl J =>
          have hxJ : x (e J) = y J := congrFun h J
          have hb_eq :
              (⟨Sum.inl J, hb⟩ :
                {b : rt.BlockIndex D // rt.isComponentBlock b}) = e J := by
            apply Subtype.ext
            rfl
          rw [hb_eq, hxJ]
          rfl
        | inr r => exact hb.elim
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ x0)).elim
  rw [hsum]
  simp only [FinProb.pi_apply]
  exact (Fintype.prod_equiv e
    (fun J : ↥(rt.components D) => (q (Sum.inl J)).mass (y J))
    (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
      (q b.1).mass (x0 b))
    (by intro J; rfl)).symm

lemma componentRsetEquivRset_symm_apply (D : Finset V)
    (h : ∀ J : ↥(rt.components D), (↥(rt.Rset J.1) → U))
    (r : ↥(rt.Rset (rt.I \ D))) :
    (rt.componentRsetEquivRset D).symm h r =
      h (LeafCondition.blockOf (rt.componentRsetBlock D)
          (rt.exists_unique_componentRsetBlock D) r)
        ⟨r.1, (rt.mem_componentRsetBlock D _ r).mp
          (LeafCondition.mem_blockOf (rt.componentRsetBlock D)
            (rt.exists_unique_componentRsetBlock D) r)⟩ := by
  classical
  let J : ↥(rt.components D) :=
    LeafCondition.blockOf (rt.componentRsetBlock D)
      (rt.exists_unique_componentRsetBlock D) r
  have hmemJ : r ∈ rt.componentRsetBlock D J :=
    LeafCondition.mem_blockOf (rt.componentRsetBlock D)
      (rt.exists_unique_componentRsetBlock D) r
  have hJ : r.1 ∈ rt.Rset J.1 := (rt.mem_componentRsetBlock D J r).mp hmemJ
  change ((rt.componentRsetEquivRset D).symm h) r = h J ⟨r.1, hJ⟩
  change (((rt.componentRsetEquiv D).trans
    (Equiv.piCongrRight (fun J : ↥(rt.components D) =>
      Equiv.arrowCongr (rt.componentRsetBlockEquiv D J) (Equiv.refl U)))).symm h) r =
    h J ⟨r.1, hJ⟩
  rw [Equiv.symm_trans_apply]
  change ((LeafCondition.blockEquiv (rt.componentRsetBlock D)
    (rt.exists_unique_componentRsetBlock D)).symm
      ((Equiv.piCongrRight (fun J : ↥(rt.components D) =>
        Equiv.arrowCongr (rt.componentRsetBlockEquiv D J) (Equiv.refl U))).symm h)) r =
    h J ⟨r.1, hJ⟩
  rw [LeafCondition.blockEquiv_symm_apply]
  change ((Equiv.piCongrRight (fun J : ↥(rt.components D) =>
    Equiv.arrowCongr (rt.componentRsetBlockEquiv D J) (Equiv.refl U))).symm h) J
      ⟨r, hmemJ⟩ = h J ⟨r.1, hJ⟩
  rfl

/-- Restricting the full root record to `Rset (I \ D)` and then applying the
full block equivalence is the same as assembling the component block
functions and converting them to functions on `Rset J`. -/
lemma restrict_blockEquiv_components_eq (D : Finset V)
    (z : ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) :
    rt.restrictRset (rt.I \ D)
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) =
      rt.componentBlockFamilyMap D
        (fun J : ↥(rt.components D) => z (Sum.inl J)) := by
  classical
  funext r
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩
  have hL : rt.restrictRset (rt.I \ D)
      ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z) r =
      z (LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot)
        ⟨rRoot, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot⟩ := by
    change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z) rRoot =
      z (LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot)
        ⟨rRoot, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot⟩
    rw [LeafCondition.blockEquiv_symm_apply]
  let J : ↥(rt.components D) :=
    LeafCondition.blockOf (rt.componentRsetBlock D)
      (rt.exists_unique_componentRsetBlock D) r
  have hmemJ : r ∈ rt.componentRsetBlock D J :=
    LeafCondition.mem_blockOf (rt.componentRsetBlock D)
      (rt.exists_unique_componentRsetBlock D) r
  have hJ : r.1 ∈ rt.Rset J.1 := (rt.mem_componentRsetBlock D J r).mp hmemJ
  have hR : rt.componentBlockFamilyMap D
      (fun J : ↥(rt.components D) => z (Sum.inl J)) r =
      z (Sum.inl J) ((rt.rootBlockEquiv J.1).symm ⟨r.1, hJ⟩) := by
    change ((rt.componentRsetEquivRset D).symm
      (fun J : ↥(rt.components D) =>
        (rt.rootBlockFunEquiv J.1).symm (z (Sum.inl J)))) r = _
    rw [rt.componentRsetEquivRset_symm_apply]
    rfl
  have hmemRoot : rRoot ∈ rt.rootBlockIndex D (Sum.inl J) := by
    rw [rt.mem_rootBlockIndex_inl]
    exact hJ
  have hblock : LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rRoot = Sum.inl J :=
    (LeafCondition.eq_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
      hmemRoot).symm
  rw [hL, hR]
  let A : ↥(rt.rootBlockIndex D (LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rRoot)) :=
    ⟨rRoot, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rRoot⟩
  let B : ↥(rt.rootBlockIndex D (Sum.inl J)) :=
    (rt.rootBlockEquiv J.1).symm ⟨r.1, hJ⟩
  let Z : (Σ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b)) → U :=
    fun p => z p.1 p.2
  have hpred : ∀ x : ↥rt.R,
      x ∈ rt.rootBlockIndex D (LeafCondition.blockOf (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) rRoot) ↔
      x ∈ rt.rootBlockIndex D (Sum.inl J) := by
    intro x
    rw [hblock]
  have hsigma :
      (⟨LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot, A⟩ :
        Σ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b)) =
      ⟨Sum.inl J, B⟩ := by
    apply Sigma.ext hblock
    rw [Subtype.heq_iff_coe_eq hpred]
    apply Subtype.ext
    rfl
  change Z ⟨LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) rRoot, A⟩ = Z ⟨Sum.inl J, B⟩
  exact congrArg Z hsigma

/-- The old root blocks that are contained in `Rset J`. -/
abbrev oldBlocksInRset (D J : Finset V) : Type _ :=
  { b : rt.BlockIndex D //
    ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b → w.1 ∈ rt.Rset J }

/-- An old root block viewed as a subset of `Rset J`. -/
noncomputable def oldBlockInRset (D J : Finset V)
    (b : rt.oldBlocksInRset D J) : Finset ↥(rt.Rset J) :=
  Finset.univ.filter (fun r : ↥(rt.Rset J) =>
    (⟨r.1, rt.Rset_subset_R J r.2⟩ : ↥rt.R) ∈ rt.rootBlockIndex D b.1)

lemma mem_oldBlockInRset (D J : Finset V) (b : rt.oldBlocksInRset D J)
    (r : ↥(rt.Rset J)) :
    r ∈ rt.oldBlockInRset D J b ↔
      (⟨r.1, rt.Rset_subset_R J r.2⟩ : ↥rt.R) ∈ rt.rootBlockIndex D b.1 := by
  simp [oldBlockInRset]

/-- The old blocks inside `Rset J` form a partition of `Rset J`. -/
lemma exists_unique_oldBlockInRset {D D' J : Finset V} (hD' : D' ⊆ D)
    (hJ : J ∈ rt.components D') (r : ↥(rt.Rset J)) :
    ∃! b : rt.oldBlocksInRset D J,
      r ∈ rt.oldBlockInRset D J b := by
  classical
  let rR : ↥rt.R := ⟨r.1, rt.Rset_subset_R J r.2⟩
  obtain ⟨b0, hb0, huniq⟩ := rt.exists_unique_rootBlock D rR
  have hb0_sub : ∀ w : ↥rt.R,
      w ∈ rt.rootBlockIndex D b0 → w.1 ∈ rt.Rset J := by
    intro w hw
    exact rt.oldBlock_subset_Rset_of_mem hD' hJ b0 hb0 hw r.2
  refine ⟨⟨b0, hb0_sub⟩, ?_, ?_⟩
  · exact (rt.mem_oldBlockInRset D J ⟨b0, hb0_sub⟩ r).mpr hb0
  · intro b hb
    have hbroot : rR ∈ rt.rootBlockIndex D b.1 :=
      (rt.mem_oldBlockInRset D J b r).mp hb
    exact Subtype.ext (huniq b.1 hbroot)

/-- Functions on `Rset J` are equivalent to functions on the old blocks
contained in `Rset J`. -/
noncomputable def oldBlockEquiv {D D' J : Finset V} {U : Type*}
    [Fintype U] [DecidableEq U] (hD' : D' ⊆ D)
    (hJ : J ∈ rt.components D') :
    (↥(rt.Rset J) → U) ≃
      ∀ b : rt.oldBlocksInRset D J,
        (↥(rt.oldBlockInRset D J b) → U) :=
  LeafCondition.blockEquiv (rt.oldBlockInRset D J)
    (rt.exists_unique_oldBlockInRset hD' hJ)

/-- An old root block is equivalent to its version inside `Rset J`. -/
noncomputable def oldBlockSubEquiv (D J : Finset V)
    (b : rt.oldBlocksInRset D J) :
    ↥(rt.rootBlockIndex D b.1) ≃ ↥(rt.oldBlockInRset D J b) where
  toFun w :=
    let r : ↥(rt.Rset J) := ⟨w.1.1, b.2 w w.2⟩
    ⟨r, (rt.mem_oldBlockInRset D J b r).mpr (by
      have hroot : (⟨r.1, rt.Rset_subset_R J r.2⟩ : ↥rt.R) = w.1 :=
        Subtype.ext rfl
      rw [hroot]
      exact w.2)⟩
  invFun r :=
    let root : ↥rt.R := ⟨r.1.1, rt.Rset_subset_R J r.1.2⟩
    ⟨root, (rt.mem_oldBlockInRset D J b r.1).mp r.2⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv r := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The new root kernel on a component `J` of `T[I \ D']` in the case without
a selected pair.  It is the product over the old root blocks contained in
`Rset J`. -/
noncomputable def newRootKernel (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (K : (J : Finset V) → RootKernel (U := U) rt J) :
    RootKernel (U := U) rt J :=
  fun xJ =>
    let x : ↥rt.I → U := fun v =>
      if h : v.1 ∈ J then xJ ⟨v.1, h⟩ else defaultU B hn
    let fam : ∀ b : rt.oldBlocksInRset D J,
        FinProb (↥(rt.oldBlockInRset D J b) → U) :=
      fun b =>
        (rt.blockDist B hpos D K x b.1).map
          (fun f : ↥(rt.rootBlockIndex D b.1) → U =>
            fun r : ↥(rt.oldBlockInRset D J b) =>
              f ((rt.oldBlockSubEquiv D J b).symm r))
    (FinProb.pi fam).map
      ((rt.oldBlockEquiv (U := U) (D := D) (D' := D') (J := J) hD' hJ).symm)

/-- The old root-block distributions inside `Rset J` depend only on the inner
values on `J`. -/
lemma blockDist_congr_on_J (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (b : rt.oldBlocksInRset D J) (x y : ↥rt.I → U)
    (hxy : ∀ v : ↥rt.I, v.1 ∈ J → x v = y v) :
    rt.blockDist B hpos D K x b.1 = rt.blockDist B hpos D K y b.1 := by
  classical
  cases hb : b.1 with
  | inl U =>
    have hU : U.1 ∈ rt.components D := U.2
    have hb2 : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D (Sum.inl U) →
        w.1 ∈ rt.Rset J := by
      intro w hw
      exact b.2 w (by rw [hb]; exact hw)
    have hUsubJ : U.1 ⊆ J := by
      obtain ⟨v, hvU⟩ := rt.component_nonempty U.2
      have hvI : v ∈ rt.I := rt.component_subset_I U.2 hvU
      have hdR : 0 < rt.dR v := hDR v hvI
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hdR
      obtain ⟨hvr, hrR⟩ := mem_nbrsIn.mp hr
      have hrRsetU : r ∈ rt.Rset U.1 := by
        rw [rt.mem_Rset]
        exact ⟨hrR, v, hvU, hvr⟩
      let rRoot : ↥rt.R := ⟨r, hrR⟩
      have hrRootBlock : rRoot ∈ rt.rootBlockIndex D (Sum.inl U) := by
        rw [rt.mem_rootBlockIndex_inl]
        exact hrRsetU
      have hrRootJ : r ∈ rt.Rset J := hb2 rRoot hrRootBlock
      exact rt.component_subset_of_Rset_inter hD' hU hJ
        ⟨r, Finset.mem_inter.mpr ⟨hrRsetU, hrRootJ⟩⟩
    have hxU : (fun v : ↥U.1 => x ⟨v.1, rt.component_subset_I U.2 v.2⟩) =
        (fun v : ↥U.1 => y ⟨v.1, rt.component_subset_I U.2 v.2⟩) := by
      funext v
      exact hxy ⟨v.1, rt.component_subset_I U.2 v.2⟩ (hUsubJ v.2)
    have hbx : rt.blockDist B hpos D K x (Sum.inl U) =
        (K U.1 (fun v : ↥U.1 => x ⟨v.1, rt.component_subset_I U.2 v.2⟩)).map
          (rt.rootBlockFunEquiv U.1).toFun := by
      rfl
    have hby : rt.blockDist B hpos D K y (Sum.inl U) =
        (K U.1 (fun v : ↥U.1 => y ⟨v.1, rt.component_subset_I U.2 v.2⟩)).map
          (rt.rootBlockFunEquiv U.1).toFun := by
      rfl
    rw [hbx, hby, hxU]
  | inr r0 =>
    let rRoot : ↥rt.R := ⟨r0.1, rt.Rset_subset_R D r0.2⟩
    have hb2 : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D (Sum.inr r0) →
        w.1 ∈ rt.Rset J := by
      intro w hw
      exact b.2 w (by rw [hb]; exact hw)
    have hrRootBlock : rRoot ∈ rt.rootBlockIndex D (Sum.inr r0) :=
      (rt.mem_rootBlockIndex_inr D r0 rRoot).mpr rfl
    have hrRootJ : rRoot.1 ∈ rt.Rset J := hb2 rRoot hrRootBlock
    have hparentJ : (rt.rootParent rRoot).1 ∈ J :=
      rt.rootParent_mem_of_mem_Rset hrRootJ
    have hxparent : x (rt.rootParent rRoot) = y (rt.rootParent rRoot) :=
      hxy (rt.rootParent rRoot) hparentJ
    have hbx : rt.blockDist B hpos D K x (Sum.inr r0) =
        (hostStep B hpos (x (rt.rootParent rRoot))).map
          (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r0)) => a) := by
      rfl
    have hby : rt.blockDist B hpos D K y (Sum.inr r0) =
        (hostStep B hpos (y (rt.rootParent rRoot))).map
          (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r0)) => a) := by
      rfl
    rw [hbx, hby, hxparent]

/-- The value of the new root kernel does not depend on how `x_J` is extended
to all of `I`. -/
lemma newRootKernel_eq_of_agree (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (xJ : ↥J → U) (x : ↥rt.I → U)
    (hx : ∀ v : ↥rt.I, ∀ hv : v.1 ∈ J, x v = xJ ⟨v.1, hv⟩) :
    (FinProb.pi (fun b : rt.oldBlocksInRset D J =>
      (rt.blockDist B hpos D K x b.1).map
        (fun f : ↥(rt.rootBlockIndex D b.1) → U =>
          fun r : ↥(rt.oldBlockInRset D J b) =>
            f ((rt.oldBlockSubEquiv D J b).symm r)))).map
        ((rt.oldBlockEquiv (U := U) (D := D) (D' := D') (J := J) hD' hJ).symm)
      = rt.newRootKernel B hpos hn hD' hJ K xJ := by
  classical
  let xcan : ↥rt.I → U := fun v =>
    if h : v.1 ∈ J then xJ ⟨v.1, h⟩ else defaultU B hn
  have hfam : (fun b : rt.oldBlocksInRset D J =>
      (rt.blockDist B hpos D K x b.1).map
        (fun f : ↥(rt.rootBlockIndex D b.1) → U =>
          fun r : ↥(rt.oldBlockInRset D J b) =>
            f ((rt.oldBlockSubEquiv D J b).symm r))) =
      (fun b : rt.oldBlocksInRset D J =>
      (rt.blockDist B hpos D K xcan b.1).map
        (fun f : ↥(rt.rootBlockIndex D b.1) → U =>
          fun r : ↥(rt.oldBlockInRset D J b) =>
            f ((rt.oldBlockSubEquiv D J b).symm r))) := by
    funext b
    have hxy : ∀ v : ↥rt.I, v.1 ∈ J → x v = xcan v := by
      intro v hv
      have hxv : x v = xJ ⟨v.1, hv⟩ := hx v hv
      have hcan : xcan v = xJ ⟨v.1, hv⟩ := by
        dsimp only [xcan]
        rw [dif_pos hv]
      rw [hxv, hcan]
    rw [rt.blockDist_congr_on_J B hpos hD' hJ hDR K b x xcan hxy]
  dsimp only [newRootKernel]
  rw [hfam]

/-- Map a function on an old root block to the corresponding function on its
version inside `Rset J`. -/
noncomputable def oldBlockFamilyMap (D J : Finset V)
    (b : rt.oldBlocksInRset D J) (f : ↥(rt.rootBlockIndex D b.1) → U) :
    ↥(rt.oldBlockInRset D J b) → U :=
  fun r => f ((rt.oldBlockSubEquiv D J b).symm r)

/-- The restriction of the old root record to `Rset J` depends only on the
old blocks inside `Rset J`. -/
lemma restrict_blockEquiv_symm_congr {D D' J : Finset V} (hD' : D' ⊆ D)
    (hJ : J ∈ rt.components D')
    {z z' : ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)}
    (hzz' : ∀ b : rt.oldBlocksInRset D J, z b.1 = z' b.1) :
    rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z)
      =
    rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z') := by
  classical
  funext r
  simp only [restrictRset, LeafCondition.blockEquiv_symm_apply]
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R J r.2⟩
  let b0 : rt.BlockIndex D :=
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hmem0 : rRoot ∈ rt.rootBlockIndex D b0 :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hb0_sub : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b0 → w.1 ∈ rt.Rset J := by
    intro w hw
    exact rt.oldBlock_subset_Rset_of_mem hD' hJ b0 hmem0 hw r.2
  have hb := hzz' ⟨b0, hb0_sub⟩
  change z b0 ⟨rRoot, hmem0⟩ = z' b0 ⟨rRoot, hmem0⟩
  exact congrFun hb ⟨rRoot, hmem0⟩

/-- Extend a family of functions on the inner vertices of `J` to all of `I`. -/
noncomputable def extendFromJ (B : BipartiteHost U) (hn : 0 < B.n)
    (J : Finset V) (xJ : ↥J → U) : ↥rt.I → U :=
  fun v => if h : v.1 ∈ J then xJ ⟨v.1, h⟩ else defaultU B hn

/-- Extend a family of old block functions to all old blocks by putting a
constant function on the blocks outside `Rset J`. -/
noncomputable def extendBlockFamily (B : BipartiteHost U) (hn : 0 < B.n)
    (D J : Finset V)
    (y : ∀ b : rt.oldBlocksInRset D J,
      (↥(rt.rootBlockIndex D b.1) → U)) :
    ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U) :=
  fun b =>
    if h : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b → w.1 ∈ rt.Rset J then
      y ⟨b, h⟩
    else
      fun _ : ↥(rt.rootBlockIndex D b) => defaultU B hn

/-- Extend a family of old block functions to all old blocks by putting a
constant function on the blocks outside `S`. -/
noncomputable def extendBlockSet (B : BipartiteHost U) (hn : 0 < B.n)
    (D : Finset V) (S : Finset (rt.BlockIndex D))
    (y : ∀ b : {b : rt.BlockIndex D // b ∈ S},
      (↥(rt.rootBlockIndex D b.1) → U)) :
    ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U) :=
  fun b =>
    if h : b ∈ S then y ⟨b, h⟩ else fun _ : ↥(rt.rootBlockIndex D b) => defaultU B hn

/-- The predicate selecting the old blocks inside `RootBlock (I \ D')`. -/
noncomputable def oldBlocksInRootBlockPred (D D' : Finset V) (b : rt.BlockIndex D) : Prop :=
  b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))

noncomputable instance oldBlocksInRootBlockPredDecidable (D D' : Finset V) :
    DecidablePred (rt.oldBlocksInRootBlockPred D D') := by
  intro b
  dsimp [oldBlocksInRootBlockPred]
  infer_instance

/-- Assemble a family on the old blocks inside `RootBlock (I \ D')` into a
function on `Rset (I \ D')`. -/
noncomputable def oldBlockAssemble (B : BipartiteHost U) (hn : 0 < B.n)
    (D D' : Finset V)
    (y : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b},
      (↥(rt.rootBlockIndex D b.1) → U)) :
    (↥(rt.Rset (rt.I \ D')) → U) :=
  rt.restrictRset (rt.I \ D')
    ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm
      (rt.extendBlockSet B hn D
        (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')))
        (fun b : {b : rt.BlockIndex D //
            b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} => y ⟨b.1, b.2⟩)))

/-- The predicate selecting the old blocks inside `RootBlock J`. -/
noncomputable def oldBlocksInComponentPred (D J : Finset V)
    (b : rt.BlockIndex D) : Prop :=
  b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J)

noncomputable instance oldBlocksInComponentPredDecidable (D J : Finset V) :
    DecidablePred (rt.oldBlocksInComponentPred D J) := by
  intro b
  dsimp [oldBlocksInComponentPred]
  infer_instance

/-- Assemble a family on the old blocks inside `RootBlock J` into a function
on `Rset J`. -/
noncomputable def oldBlockAssembleJ (B : BipartiteHost U) (hn : 0 < B.n)
    (D J : Finset V)
    (y : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInComponentPred D J b},
      (↥(rt.rootBlockIndex D b.1) → U)) :
    (↥(rt.Rset J) → U) :=
  rt.restrictRset J
    ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm
      (rt.extendBlockSet B hn D
        (rt.oldBlocksContainedIn D (rt.rootBlock J))
        (fun b : {b : rt.BlockIndex D //
            b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J)} => y ⟨b.1, b.2⟩)))

/-- Every old block inside `RootBlock (I \ D')` belongs to a unique component
of `D'`. -/
lemma exists_unique_component_containing_oldBlock {D D' : Finset V}
    (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (b : rt.BlockIndex D)
    (hb : b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))) :
    ∃! J : ↥(rt.components D'),
      b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1) := by
  classical
  have hb' : b ∈ (rt.components D').biUnion
      (fun J => rt.oldBlocksContainedIn D (rt.rootBlock J)) := by
    rw [rt.oldBlocksContainedIn_biUnion_components hD']
    exact hb
  obtain ⟨J, hJ, hbJ⟩ := Finset.mem_biUnion.mp hb'
  refine ⟨⟨J, hJ⟩, hbJ, ?_⟩
  intro J' hbJ'
  by_contra hne
  have hne' : J'.1 ≠ J := fun h => hne (Subtype.ext h)
  exact (Finset.disjoint_left.mp
    (rt.oldBlocksContainedIn_disjoint hD' hDR J'.2 hJ hne')) hbJ' hbJ

/-- The component of `D'` containing a given old block. -/
noncomputable def oldBlockComponent {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b}) :
    ↥(rt.components D') :=
  Classical.choose (rt.exists_unique_component_containing_oldBlock hD' hDR b.1 b.2)

lemma oldBlockComponent_mem {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b}) :
    b.1 ∈ rt.oldBlocksContainedIn D
      (rt.rootBlock (rt.oldBlockComponent hD' hDR b).1) := by
  exact (Classical.choose_spec
    (rt.exists_unique_component_containing_oldBlock hD' hDR b.1 b.2)).1

lemma eq_oldBlockComponent {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b})
    {J : ↥(rt.components D')}
    (hJ : b.1 ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1)) :
    J = rt.oldBlockComponent hD' hDR b := by
  exact (Classical.choose_spec
    (rt.exists_unique_component_containing_oldBlock hD' hDR b.1 b.2)).2 J hJ

/-- The fiber of `oldBlockComponent` over a component is equivalent to the
subtype of old blocks inside that component's root block. -/
noncomputable def oldBlockFiberEquiv {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) (J : ↥(rt.components D')) :
    {b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR b = J} ≃
      {b : rt.BlockIndex D // rt.oldBlocksInComponentPred D J.1 b} where
  toFun b := ⟨b.1.1, by
    have hmem := rt.oldBlockComponent_mem hD' hDR b.1
    rw [b.2] at hmem
    exact hmem⟩
  invFun b := ⟨⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
      (rt.component_subset_I_sdiff J.2) b.1 b.2⟩, by
    exact (rt.eq_oldBlockComponent hD' hDR
      ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
        (rt.component_subset_I_sdiff J.2) b.1 b.2⟩ b.2).symm⟩
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv b := by
    apply Subtype.ext
    rfl

set_option maxHeartbeats 2000000 in
/-- The product over the fiber of `oldBlockComponent` reindexes to the product
over the old blocks inside `RootBlock J`. -/
lemma oldBlockFiber_pi_map {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (J : ↥(rt.components D')) :
    (FinProb.pi (fun b : {b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR b = J} =>
      rt.blockDist B hpos D K x b.1.1)).map
      (fun y (a : {a : rt.BlockIndex D //
          rt.oldBlocksInComponentPred D J.1 a}) =>
        (show ↥(rt.rootBlockIndex D a.1) → U from
          y ((rt.oldBlockFiberEquiv hD' hDR J).symm a))) =
    FinProb.pi (fun a : {a : rt.BlockIndex D //
        rt.oldBlocksInComponentPred D J.1 a} =>
      rt.blockDist B hpos D K x a.1) := by
  classical
  let e := rt.oldBlockFiberEquiv hD' hDR J
  let pF : ∀ b : {b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} //
      rt.oldBlockComponent hD' hDR b = J},
      FinProb (↥(rt.rootBlockIndex D b.1.1) → U) :=
    fun b => rt.blockDist B hpos D K x b.1.1
  let pC : ∀ a : {a : rt.BlockIndex D //
      rt.oldBlocksInComponentPred D J.1 a},
      FinProb (↥(rt.rootBlockIndex D a.1) → U) :=
    fun a => rt.blockDist B hpos D K x a.1
  let F : (∀ b : {b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} //
      rt.oldBlockComponent hD' hDR b = J},
      (↥(rt.rootBlockIndex D b.1.1) → U)) →
      (∀ a : {a : rt.BlockIndex D //
        rt.oldBlocksInComponentPred D J.1 a},
        (↥(rt.rootBlockIndex D a.1) → U)) :=
    fun y a => show ↥(rt.rootBlockIndex D a.1) → U from y (e.symm a)
  change (FinProb.pi pF).map F = FinProb.pi pC
  apply FinProb.ext_mass
  funext z
  rw [FinProb.map_apply]
  let y0 : ∀ b : {b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} //
      rt.oldBlockComponent hD' hDR b = J},
      (↥(rt.rootBlockIndex D b.1.1) → U) := fun b => z (e b)
  have hy0_eq : F y0 = z := by
    funext a
    have h : e (e.symm a) = a := e.apply_symm_apply a
    have hheq : HEq (z (e (e.symm a))) (z a) := by
      rw [h]
    exact eq_of_heq hheq
  have hsum : (∑ y : (∀ b : {b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR b = J},
        (↥(rt.rootBlockIndex D b.1.1) → U)),
      if F y = z then
        (FinProb.pi pF).mass y else 0) = (FinProb.pi pF).mass y0 := by
    rw [Finset.sum_eq_single y0]
    · simp [hy0_eq]
    · intro y _ hy
      have hne : F y ≠ z := by
        intro h
        apply hy
        funext b
        have hb : y (e.symm (e b)) = z (e b) := congrFun h (e b)
        have hcomp : e.symm (e b) = b := e.symm_apply_apply b
        have hheq : HEq (y (e.symm (e b))) (y b) := by
          rw [hcomp]
        exact (eq_of_heq hheq).symm.trans hb
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ y0)).elim
  rw [hsum]
  simp only [FinProb.pi_apply]
  have hprod : (∏ b : {b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} //
      rt.oldBlockComponent hD' hDR b = J},
      (pF b).mass (y0 b)) =
      ∏ a : {a : rt.BlockIndex D //
        rt.oldBlocksInComponentPred D J.1 a}, (pC a).mass (z a) := by
    apply Fintype.prod_equiv e
    intro b
    rfl
  rw [hprod]

/-- The fiber assembly map: assemble a family on the fiber over `J` using the
single-`J` old-block assembly. -/
noncomputable def oldBlockAssembleFiber {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (B : BipartiteHost U) (hn : 0 < B.n) (J : ↥(rt.components D'))
    (y : ∀ b : {b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR b = J},
      (↥(rt.rootBlockIndex D b.1.1) → U)) :
    (↥(rt.Rset J.1) → U) :=
  rt.oldBlockAssembleJ B hn D J.1
    (fun a : {a : rt.BlockIndex D // rt.oldBlocksInComponentPred D J.1 a} =>
      (show ↥(rt.rootBlockIndex D a.1) → U from
        y ((rt.oldBlockFiberEquiv hD' hDR J).symm a)))


/-- If two full old-block families agree on the old blocks inside
`RootBlock J`, then their restrictions to `Rset J` agree. -/
lemma restrict_blockEquiv_symm_congr_component {D D' J : Finset V}
    (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    {z z' : ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)}
    (hzz' : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInComponentPred D J b},
      z b.1 = z' b.1) :
    rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) =
      rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z') := by
  classical
  funext r
  simp only [restrictRset, LeafCondition.blockEquiv_symm_apply]
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R J r.2⟩
  let b0 : rt.BlockIndex D :=
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hmem0 : rRoot ∈ rt.rootBlockIndex D b0 :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hb0R : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b0 → w.1 ∈ rt.Rset J := by
    intro w hw
    exact rt.oldBlock_subset_Rset_of_mem hD' hJ b0 hmem0 hw r.2
  have hb0 : b0 ∈ rt.oldBlocksContainedIn D (rt.rootBlock J) := by
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    exact (rt.mem_rootBlock).mpr (hb0R w hw)
  have hb := hzz' ⟨b0, hb0⟩
  change z b0 ⟨rRoot, hmem0⟩ = z' b0 ⟨rRoot, hmem0⟩
  exact congrFun hb ⟨rRoot, hmem0⟩

/-- The `Rset J`-marginal of the old root law. -/
noncomputable def newRootKernelMarginal (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    (D J : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J) :
    RootKernel (U := U) rt J :=
  fun xJ =>
    (rt.rootLaw B hpos D K (rt.extendFromJ B hn J xJ)).map (rt.restrictRset J)

lemma rootLaw_map_restrictRset_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    {D J : Finset V} (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset J) =
      (FinProb.pi (rt.blockDist B hpos D K x)).map
        (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
          rt.restrictRset J
            ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)).symm z)) := by
  change ((FinProb.pi (rt.blockDist B hpos D K x)).map
      (LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm).map (rt.restrictRset J) =
    (FinProb.pi (rt.blockDist B hpos D K x)).map
      (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
        rt.restrictRset J
          ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm z))
  rw [FinProb.map_map]
  rfl

lemma rootLaw_map_restrict_eq_of_agree (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (xJ : ↥J → U) (x : ↥rt.I → U)
    (hx : ∀ v : ↥rt.I, ∀ hv : v.1 ∈ J, x v = xJ ⟨v.1, hv⟩) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset J) =
      (rt.rootLaw B hpos D K (rt.extendFromJ B hn J xJ)).map
        (rt.restrictRset J) := by
  classical
  let xcan : ↥rt.I → U := rt.extendFromJ B hn J xJ
  let S := {b : rt.BlockIndex D //
    ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b → w.1 ∈ rt.Rset J}
  let g : (∀ b : S, (↥(rt.rootBlockIndex D b.1) → U)) →
      (↥(rt.Rset J) → U) :=
    fun y => rt.restrictRset J
      ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm
        (rt.extendBlockFamily B hn D J y))
  have hF : (fun z : (∀ b : rt.BlockIndex D,
        (↥(rt.rootBlockIndex D b) → U)) =>
      rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z))
      = fun z => g (fun b : S => z b.1) := by
    funext z
    have hcongr := rt.restrict_blockEquiv_symm_congr hD' hJ (z := z)
      (z' := rt.extendBlockFamily B hn D J (fun b : S => z b.1))
      (by
        intro b
        have h : rt.extendBlockFamily B hn D J (fun c : S => z c.1) b.1 = z b.1 := by
          change (if h : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b.1 → w.1 ∈ rt.Rset J then
            (fun c : S => z c.1) ⟨b.1, h⟩ else
            fun _ : ↥(rt.rootBlockIndex D b.1) => defaultU B hn) = z b.1
          rw [dif_pos b.2]
        exact h.symm)
    exact hcongr
  have hxy : ∀ v : ↥rt.I, v.1 ∈ J → x v = xcan v := by
    intro v hv
    have h1 : x v = xJ ⟨v.1, hv⟩ := hx v hv
    have h2 : xcan v = xJ ⟨v.1, hv⟩ := by
      change (if h : v.1 ∈ J then xJ ⟨v.1, h⟩ else defaultU B hn) = xJ ⟨v.1, hv⟩
      rw [dif_pos hv]
    rw [h1, h2]
  have hpi_x := LeafCondition.pi_map_pred (p := rt.blockDist B hpos D K x)
    (P := fun b : rt.BlockIndex D =>
      ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b → w.1 ∈ rt.Rset J) (g := g)
  have hpi_xcan := LeafCondition.pi_map_pred (p := rt.blockDist B hpos D K xcan)
    (P := fun b : rt.BlockIndex D =>
      ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b → w.1 ∈ rt.Rset J) (g := g)
  rw [rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := J) K x,
    rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := J) K xcan]
  rw [hF, hpi_x, hpi_xcan]
  have hp : (fun b : S => rt.blockDist B hpos D K x b.1) =
      (fun b : S => rt.blockDist B hpos D K xcan b.1) := by
    funext b
    exact rt.blockDist_congr_on_J B hpos hD' hJ hDR K b x xcan hxy
  rw [hp]

/-- The kernel-level extension independence of `newRootKernelMarginal`. -/
lemma newRootKernelMarginal_eq_of_agree (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (xJ : ↥J → U) (x : ↥rt.I → U)
    (hx : ∀ v : ↥rt.I, ∀ hv : v.1 ∈ J, x v = xJ ⟨v.1, hv⟩) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset J) =
      rt.newRootKernelMarginal B hpos hn D J K xJ := by
  change (rt.rootLaw B hpos D K x).map (rt.restrictRset J) =
    (rt.rootLaw B hpos D K (rt.extendFromJ B hn J xJ)).map
      (rt.restrictRset J)
  exact rt.rootLaw_map_restrict_eq_of_agree B hpos hn hD' hJ hDR K xJ x hx

/-- The `Rset (I \ D')`-marginal of the old phase root law as a product over
the old blocks inside `RootBlock (I \ D')`. -/
lemma rootLaw_map_restrictRset_union_blocks (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset (rt.I \ D')) =
      (FinProb.pi (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInRootBlockPred D D' b} =>
        rt.blockDist B hpos D K x b.1)).map
        (rt.oldBlockAssemble B hn D D') := by
  rw [rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := rt.I \ D') K x]
  have hmap : (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
        rt.restrictRset (rt.I \ D')
          ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm z))
      = (fun z => rt.oldBlockAssemble B hn D D'
          (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D' b} => z b.1)) := by
    funext z
    change rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) =
      rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm
          (rt.extendBlockSet B hn D
            (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')))
            (fun b : {b : rt.BlockIndex D //
              b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} => z b.1)))
    apply rt.restrict_blockEquiv_symm_congr_union hD'
    intro b hb
    change z b = (if h : b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) then
      (fun b : {b : rt.BlockIndex D //
        b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} => z b.1) ⟨b, h⟩
      else fun _ : ↥(rt.rootBlockIndex D b) => defaultU B hn)
    rw [dif_pos hb]
  rw [hmap]
  have hpi := LeafCondition.pi_map_pred
    (p := rt.blockDist B hpos D K x)
    (P := rt.oldBlocksInRootBlockPred D D')
    (g := rt.oldBlockAssemble B hn D D')
  rw [hpi]

/-- The `Rset J`-marginal of the old phase root law as a product over the old
blocks inside `RootBlock J`. -/
lemma rootLaw_map_restrictRset_component_blocks (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset J) =
      (FinProb.pi (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInComponentPred D J b} =>
        rt.blockDist B hpos D K x b.1)).map
        (rt.oldBlockAssembleJ B hn D J) := by
  rw [rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := J) K x]
  have hmap : (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
        rt.restrictRset J
          ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm z))
      = (fun z => rt.oldBlockAssembleJ B hn D J
          (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInComponentPred D J b} => z b.1)) := by
    funext z
    change rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) =
      rt.restrictRset J
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm
          (rt.extendBlockSet B hn D
            (rt.oldBlocksContainedIn D (rt.rootBlock J))
            (fun b : {b : rt.BlockIndex D //
              b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J)} => z b.1)))
    apply rt.restrict_blockEquiv_symm_congr_component hD' hJ
    intro b
    change z b.1 = (if h : b.1 ∈ rt.oldBlocksContainedIn D (rt.rootBlock J) then
      (fun b : {b : rt.BlockIndex D //
        b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J)} => z b.1) ⟨b.1, h⟩
      else fun _ : ↥(rt.rootBlockIndex D b.1) => defaultU B hn)
    have hb : b.1 ∈ rt.oldBlocksContainedIn D (rt.rootBlock J) := b.2
    rw [dif_pos hb]
  rw [hmap]
  have hpi := LeafCondition.pi_map_pred
    (p := rt.blockDist B hpos D K x)
    (P := rt.oldBlocksInComponentPred D J)
    (g := rt.oldBlockAssembleJ B hn D J)
  rw [hpi]

/-- The single-component old-block product equals the `Rset J`-marginal of the
old root law, i.e. `newRootKernelMarginal`. -/
lemma rootLaw_map_restrictRset_component_blocks_eq_marginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (FinProb.pi (fun b : {b : rt.BlockIndex D //
        rt.oldBlocksInComponentPred D J b} =>
      rt.blockDist B hpos D K x b.1)).map
      (rt.oldBlockAssembleJ B hn D J) =
    rt.newRootKernelMarginal B hpos hn D J K
      (fun v : ↥J => x ⟨v.1, rt.component_subset_I hJ v.2⟩) := by
  rw [← rt.rootLaw_map_restrictRset_component_blocks B hpos hn hD' hJ K x]
  exact rt.newRootKernelMarginal_eq_of_agree B hpos hn hD' hJ hDR K
    (fun v : ↥J => x ⟨v.1, rt.component_subset_I hJ v.2⟩) x
    (by
      intro v hv
      exact congrArg x (Subtype.ext rfl))

/-- The fiber assembly equals `newRootKernelMarginal` at the restriction of `x`
to `J`. -/
lemma oldBlockAssembleFiber_eq_marginal (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (J : ↥(rt.components D')) :
    (FinProb.pi (fun b : {b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR b = J} =>
      rt.blockDist B hpos D K x b.1.1)).map
      (rt.oldBlockAssembleFiber hD' hDR B hn J) =
    rt.newRootKernelMarginal B hpos hn D J.1 K
      (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩) := by
  classical
  let e := rt.oldBlockFiberEquiv hD' hDR J
  let F : (∀ b : {b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} //
      rt.oldBlockComponent hD' hDR b = J},
      (↥(rt.rootBlockIndex D b.1.1) → U)) →
      (∀ a : {a : rt.BlockIndex D //
        rt.oldBlocksInComponentPred D J.1 a},
        (↥(rt.rootBlockIndex D a.1) → U)) :=
    fun y a => show ↥(rt.rootBlockIndex D a.1) → U from y (e.symm a)
  change (FinProb.pi (fun b : {b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} //
      rt.oldBlockComponent hD' hDR b = J} =>
      rt.blockDist B hpos D K x b.1.1)).map
      (rt.oldBlockAssembleJ B hn D J.1 ∘ F) = _
  rw [← FinProb.map_map]
  rw [rt.oldBlockFiber_pi_map hD' hDR B hpos K x J]
  exact rt.rootLaw_map_restrictRset_component_blocks_eq_marginal
    B hpos hn hD' J.2 hDR K x

/-- The union old-block assembly factors over the components of `D'`. -/
lemma oldBlockAssemble_eq_components (B : BipartiteHost U) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D)
    (y : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b},
      (↥(rt.rootBlockIndex D b.1) → U)) :
    rt.oldBlockAssemble B hn D D' y =
      (rt.componentRsetEquivRset D').symm
        (fun J : ↥(rt.components D') =>
          rt.oldBlockAssembleJ B hn D J.1
            (fun b : {b : rt.BlockIndex D //
                rt.oldBlocksInComponentPred D J.1 b} =>
              y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
                (rt.component_subset_I_sdiff J.2) b.1 b.2⟩)) := by
  funext r
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ D') r.2⟩
  let b0 : rt.BlockIndex D :=
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hmem0 : rRoot ∈ rt.rootBlockIndex D b0 :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
  have hb0 : b0 ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) := by
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    rw [rt.mem_rootBlock]
    exact rt.oldBlock_subset_Rset_sdiff_of_mem hD' b0 hmem0 hw r.2
  have hL : rt.oldBlockAssemble B hn D D' y r =
      y ⟨b0, hb0⟩ ⟨rRoot, hmem0⟩ := by
    change rt.restrictRset (rt.I \ D')
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm
          (rt.extendBlockSet B hn D
            (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')))
            (fun b : {b : rt.BlockIndex D //
              b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} =>
              y ⟨b.1, b.2⟩))) r = _
    change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm
        (rt.extendBlockSet B hn D
          (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')))
          (fun b : {b : rt.BlockIndex D //
            b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} =>
            y ⟨b.1, b.2⟩))) rRoot = _
    rw [LeafCondition.blockEquiv_symm_apply]
    change rt.extendBlockSet B hn D
        (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')))
        (fun b : {b : rt.BlockIndex D //
          b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} =>
          y ⟨b.1, b.2⟩) b0 ⟨rRoot, hmem0⟩ = _
    change (if h : b0 ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) then
      (fun b : {b : rt.BlockIndex D //
        b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} =>
        y ⟨b.1, b.2⟩) ⟨b0, h⟩
      else fun _ : ↥(rt.rootBlockIndex D b0) => defaultU B hn)
        ⟨rRoot, hmem0⟩ = _
    rw [dif_pos hb0]
  rw [hL]
  rw [rt.componentRsetEquivRset_symm_apply]
  let J : ↥(rt.components D') :=
    LeafCondition.blockOf (rt.componentRsetBlock D')
      (rt.exists_unique_componentRsetBlock D') r
  have hJmem : r ∈ rt.componentRsetBlock D' J :=
    LeafCondition.mem_blockOf (rt.componentRsetBlock D')
      (rt.exists_unique_componentRsetBlock D') r
  have hrJ : r.1 ∈ rt.Rset J.1 :=
    (rt.mem_componentRsetBlock D' J r).mp hJmem
  have hJcomp : J.1 ∈ rt.components D' := J.2
  change y ⟨b0, hb0⟩ ⟨rRoot, hmem0⟩ =
    rt.oldBlockAssembleJ B hn D J.1
      (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInComponentPred D J.1 b} =>
        y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
          (rt.component_subset_I_sdiff J.2) b.1 b.2⟩)
      ⟨r.1, hrJ⟩
  let rRootJ : ↥rt.R := ⟨r.1, rt.Rset_subset_R J.1 hrJ⟩
  let b0J : rt.BlockIndex D :=
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRootJ
  have hmem0J : rRootJ ∈ rt.rootBlockIndex D b0J :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRootJ
  have hb0J : b0J ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1) := by
    rw [rt.mem_oldBlocksContainedIn]
    intro w hw
    exact (rt.mem_rootBlock).mpr
      (rt.oldBlock_subset_Rset_of_mem hD' hJcomp b0J hmem0J hw hrJ)
  have hb0J_union : b0J ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) :=
    rt.oldBlocksContainedIn_mono_rootBlock
      (rt.component_subset_I_sdiff hJcomp) b0J hb0J
  have hJval : rt.oldBlockAssembleJ B hn D J.1
      (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInComponentPred D J.1 b} =>
        y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
          (rt.component_subset_I_sdiff J.2) b.1 b.2⟩)
      ⟨r.1, hrJ⟩ =
      y ⟨b0J, hb0J_union⟩ ⟨rRootJ, hmem0J⟩ := by
    change rt.restrictRset J.1
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm
          (rt.extendBlockSet B hn D
            (rt.oldBlocksContainedIn D (rt.rootBlock J.1))
            (fun b : {b : rt.BlockIndex D //
              b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1)} =>
              y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
                (rt.component_subset_I_sdiff J.2) b.1 b.2⟩))) ⟨r.1, hrJ⟩ = _
    change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm
        (rt.extendBlockSet B hn D
          (rt.oldBlocksContainedIn D (rt.rootBlock J.1))
          (fun b : {b : rt.BlockIndex D //
            b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1)} =>
            y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
              (rt.component_subset_I_sdiff J.2) b.1 b.2⟩))) rRootJ = _
    rw [LeafCondition.blockEquiv_symm_apply]
    change rt.extendBlockSet B hn D
        (rt.oldBlocksContainedIn D (rt.rootBlock J.1))
        (fun b : {b : rt.BlockIndex D //
          b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1)} =>
          y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
            (rt.component_subset_I_sdiff J.2) b.1 b.2⟩) b0J ⟨rRootJ, hmem0J⟩ = _
    change (if h : b0J ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1) then
      (fun b : {b : rt.BlockIndex D //
        b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J.1)} =>
        y ⟨b.1, rt.oldBlocksContainedIn_mono_rootBlock
          (rt.component_subset_I_sdiff J.2) b.1 b.2⟩) ⟨b0J, h⟩
      else fun _ : ↥(rt.rootBlockIndex D b0J) => defaultU B hn)
        ⟨rRootJ, hmem0J⟩ = _
    rw [dif_pos hb0J]
  rw [hJval]

/-- The `Rset(I \ D)`-marginal of the phase root law is the product of the
component kernels, assembled by the component root equivalence. -/
lemma rootLaw_map_restrictRset_components (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset (rt.I \ D)) =
      (FinProb.pi (fun J : ↥(rt.components D) =>
        K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩))).map
        (rt.componentRsetEquivRset D).symm := by
  classical
  let p : ∀ b : rt.BlockIndex D, FinProb (↥(rt.rootBlockIndex D b) → U) :=
    rt.blockDist B hpos D K x
  rw [rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := rt.I \ D) K x]
  have hmap : (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
        rt.restrictRset (rt.I \ D)
          ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm z))
      = (fun z => rt.componentBlockFamilyMap D
          (fun J : ↥(rt.components D) => z (Sum.inl J))) := by
    funext z
    exact rt.restrict_blockEquiv_components_eq D z
  rw [hmap]
  let g : (∀ b : {b : rt.BlockIndex D // rt.isComponentBlock b},
      (↥(rt.rootBlockIndex D b.1) → U)) → (↥(rt.Rset (rt.I \ D)) → U) :=
    fun y => rt.componentBlockFamilyMap D
      (fun J : ↥(rt.components D) =>
        (rt.rootBlockIndex_inlBlockIndexEquiv D J) ▸
          y (rt.inlBlockIndexEquiv D J))
  have hg : (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
        rt.componentBlockFamilyMap D
          (fun J : ↥(rt.components D) => z (Sum.inl J)))
      = (fun z => g (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
          z b.1)) := by
    funext z
    rfl
  rw [hg]
  have hpi := LeafCondition.pi_map_pred (p := p)
    (P := fun b : rt.BlockIndex D => rt.isComponentBlock b) (g := g)
  rw [hpi]
  have hg2 : (FinProb.pi (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
        p b.1)).map g =
      ((FinProb.pi (fun b : {b : rt.BlockIndex D // rt.isComponentBlock b} =>
        p b.1)).map (fun y (J : ↥(rt.components D)) =>
          (rt.rootBlockIndex_inlBlockIndexEquiv D J) ▸
            y (rt.inlBlockIndexEquiv D J))).map
          (rt.componentBlockFamilyMap D) := by
    rw [FinProb.map_map]
    rfl
  rw [hg2]
  rw [rt.pi_inlBlockIndex D p]
  have hblock : (fun J : ↥(rt.components D) => p (Sum.inl J)) =
      (fun J : ↥(rt.components D) =>
        (K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
          (rt.rootBlockFunEquiv J.1)) := by
    funext J
    rfl
  rw [hblock]
  let R : (∀ J : ↥(rt.components D), (↥(rt.rootBlock J.1) → U)) →
      (∀ J : ↥(rt.components D), (↥(rt.Rset J.1) → U)) :=
    fun y J => (rt.rootBlockFunEquiv J.1).symm (y J)
  let C : (∀ J : ↥(rt.components D), (↥(rt.Rset J.1) → U)) →
      (↥(rt.Rset (rt.I \ D)) → U) :=
    fun y => (rt.componentRsetEquivRset D).symm y
  have hmapC : (FinProb.pi (fun J : ↥(rt.components D) =>
        (K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
          (rt.rootBlockFunEquiv J.1))).map (rt.componentBlockFamilyMap D) =
      ((FinProb.pi (fun J : ↥(rt.components D) =>
        (K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
          (rt.rootBlockFunEquiv J.1))).map R).map C := by
    rw [FinProb.map_map]
    rfl
  rw [hmapC]
  have hpi2 := LeafCondition.pi_map_equiv
    (p := fun J : ↥(rt.components D) =>
      (K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
        (rt.rootBlockFunEquiv J.1))
    (e := fun J : ↥(rt.components D) => (rt.rootBlockFunEquiv J.1).symm)
  rw [hpi2]
  have hcancel : (fun J : ↥(rt.components D) =>
      ((K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
        (rt.rootBlockFunEquiv J.1)).map (rt.rootBlockFunEquiv J.1).symm)
      = fun J : ↥(rt.components D) =>
        K J.1 (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩) := by
    funext J
    rw [FinProb.map_map]
    have hcomp :
        (rt.rootBlockFunEquiv (U := U) J.1).symm ∘
          (rt.rootBlockFunEquiv (U := U) J.1) = id := by
      funext y
      simp
    rw [hcomp]
    apply FinProb.ext_mass
    funext z
    rw [FinProb.map_apply]
    simp
  rw [hcancel]

/-- The `Rset(I \ D')`-marginal of the old phase root law is the product of the
new kernel values `newRootKernelMarginal`, assembled by the component root
equivalence. -/
lemma rootLaw_map_restrictRset_old_components (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset (rt.I \ D')) =
      (FinProb.pi (fun J : ↥(rt.components D') =>
        rt.newRootKernelMarginal B hpos hn D J.1 K
          (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩))).map
        (rt.componentRsetEquivRset D').symm := by
  classical
  rw [rt.rootLaw_map_restrictRset_union_blocks B hpos hn hD' K x]
  let ι := {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b}
  let κ := ↥(rt.components D')
  let f : ι → κ := fun b => rt.oldBlockComponent hD' hDR b
  let P : ∀ b : ι, FinProb (↥(rt.rootBlockIndex D b.1) → U) :=
    fun b => rt.blockDist B hpos D K x b.1
  let R : (∀ b : ι, (↥(rt.rootBlockIndex D b.1) → U)) →
      (∀ J : κ, ∀ b : {b : ι // f b = J},
        (↥(rt.rootBlockIndex D b.1.1) → U)) :=
    fun x J b => x b.1
  let Φ : (∀ b : ι, (↥(rt.rootBlockIndex D b.1) → U)) →
      (∀ J : κ, (↥(rt.Rset J.1) → U)) :=
    fun x J => rt.oldBlockAssembleJ B hn D J.1
      (fun a : {a : rt.BlockIndex D //
          rt.oldBlocksInComponentPred D J.1 a} =>
        x ⟨a.1, rt.oldBlocksContainedIn_mono_rootBlock
          (rt.component_subset_I_sdiff J.2) a.1 a.2⟩)
  let g : (∀ J : κ, (↥(rt.Rset J.1) → U)) →
      (↥(rt.Rset (rt.I \ D')) → U) :=
    fun y => (rt.componentRsetEquivRset D').symm y
  change (FinProb.pi P).map (rt.oldBlockAssemble B hn D D') = _
  have hΦ : rt.oldBlockAssemble B hn D D' = g ∘ Φ := by
    funext y
    rw [rt.oldBlockAssemble_eq_components B hn hD']
    rfl
  rw [hΦ]
  rw [← FinProb.map_map]
  have hinner : (FinProb.pi P).map Φ =
      FinProb.pi (fun J : κ =>
        rt.newRootKernelMarginal B hpos hn D J.1 K
          (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)) := by
    let Ψ : (∀ J : κ, ∀ b : {b : ι // f b = J},
        (↥(rt.rootBlockIndex D b.1.1) → U)) →
        (∀ J : κ, (↥(rt.Rset J.1) → U)) :=
      fun y J => rt.oldBlockAssembleFiber hD' hDR B hn J (y J)
    have hΦR : Φ = Ψ ∘ R := by
      funext x J
      change rt.oldBlockAssembleJ B hn D J.1
          (fun a : {a : rt.BlockIndex D //
            rt.oldBlocksInComponentPred D J.1 a} =>
            x ⟨a.1, rt.oldBlocksContainedIn_mono_rootBlock
              (rt.component_subset_I_sdiff J.2) a.1 a.2⟩) =
        rt.oldBlockAssembleFiber hD' hDR B hn J
          (fun b : {b : ι // f b = J} => x b.1)
      congr 1
    rw [hΦR]
    rw [← FinProb.map_map]
    have hpart := LeafCondition.pi_partition (p := P) (f := f)
    rw [hpart]
    rw [LeafCondition.pi_map_map
      (p := fun J : κ => FinProb.pi (fun b : {b : ι // f b = J} => P b.1))
      (g := fun J : κ => rt.oldBlockAssembleFiber hD' hDR B hn J)]
    apply LeafCondition.pi_congr
    intro J
    exact rt.oldBlockAssembleFiber_eq_marginal B hpos hn hD' hDR K x J
  rw [hinner]

/-- The updated kernel `newRootKernelMarginal` makes the old phase root law and
the new phase root law have the same `Rset(I \ D')`-marginal. -/
lemma rootLaw_map_restrictRset_eq_updated (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset (rt.I \ D')) =
      (rt.rootLaw B hpos D' (fun J => rt.newRootKernelMarginal B hpos hn D J K) x).map
        (rt.restrictRset (rt.I \ D')) := by
  rw [rt.rootLaw_map_restrictRset_old_components B hpos hn hD' hDR K x]
  rw [rt.rootLaw_map_restrictRset_components B hpos D'
    (fun J => rt.newRootKernelMarginal B hpos hn D J K) x]

end LeafRootedTree

end KernelUpdate

end LeafCondition
