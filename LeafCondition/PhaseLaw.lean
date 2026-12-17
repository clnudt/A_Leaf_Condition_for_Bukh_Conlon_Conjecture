import LeafCondition.PhaseBasic
import LeafCondition.ComponentPartition
import LeafCondition.PartitionEquiv
import LeafCondition.HostStep
import LeafCondition.ProbExtra
import Mathlib

/-!
# The phase root law

Given root kernels for the components of `T[I \ D]` and ordinary uniform root
trials at `D`, this file constructs the joint law of `(X_I, W)`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace FinProb

lemma map_equiv_mass {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (e : α ≃ β) (b : β) :
    (p.map e).mass b = p.mass (e.symm b) := by
  rw [FinProb.map_apply]
  have hsum : (∑ a : α, if e a = b then p.mass a else 0) =
      (if e (e.symm b) = b then p.mass (e.symm b) else 0) := by
    refine Fintype.sum_eq_single (M := ℝ) (e.symm b) ?_
    intro a hne
    have h : e a ≠ b := by
      intro h
      apply hne
      apply e.injective
      exact h.trans (e.apply_symm_apply b).symm
    simp [h]
  rw [hsum]
  simp

end FinProb

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The block index: a component of `T[I \ D]`, or a root at `D`. -/
noncomputable abbrev BlockIndex (D : Finset V) : Type _ :=
  ↥(rt.components D) ⊕ ↥(rt.Rset D)

/-- The roots adjacent to a set `J`, as a finset of the root type. -/
noncomputable def rootBlock (J : Finset V) : Finset (↥rt.R) :=
  Finset.univ.filter (fun r : ↥rt.R => r.1 ∈ rt.Rset J)

/-- The block of roots belonging to a component or to a particular root at `D`. -/
noncomputable abbrev rootBlockIndex (D : Finset V) :
    BlockIndex rt D → Finset (↥rt.R)
  | Sum.inl J => rt.rootBlock J.1
  | Sum.inr r => {⟨r.1, rt.Rset_subset_R D r.2⟩}

@[simp] lemma mem_rootBlock {J : Finset V} {w : ↥rt.R} :
    w ∈ rt.rootBlock J ↔ w.1 ∈ rt.Rset J := by
  simp [rootBlock]

lemma mem_rootBlockIndex_inl (D : Finset V) (J : ↥(rt.components D)) (w : ↥rt.R) :
    w ∈ rt.rootBlockIndex D (Sum.inl J) ↔ w.1 ∈ rt.Rset J.1 := by
  simp [rootBlockIndex]

lemma mem_rootBlockIndex_inr (D : Finset V) (r : ↥(rt.Rset D)) (w : ↥rt.R) :
    w ∈ rt.rootBlockIndex D (Sum.inr r) ↔ w = ⟨r.1, rt.Rset_subset_R D r.2⟩ := by
  simp [rootBlockIndex]

lemma exists_unique_rootBlock (D : Finset V) (w : ↥rt.R) :
    ∃! b : BlockIndex rt D, w ∈ rt.rootBlockIndex D b := by
  classical
  by_cases hD : w.1 ∈ rt.Rset D
  · refine ⟨Sum.inr ⟨w.1, hD⟩, ?_, ?_⟩
    · change w ∈ rt.rootBlockIndex D (Sum.inr ⟨w.1, hD⟩)
      rw [rt.mem_rootBlockIndex_inr]
    · intro b hb
      cases b with
      | inl J =>
          have hwJ : w.1 ∈ rt.Rset J.1 :=
            (rt.mem_rootBlockIndex_inl D J w).mp hb
          have hJsub : J.1 ⊆ rt.I \ D := rt.component_subset_I_sdiff J.2
          have hmemID : w.1 ∈ rt.Rset (rt.I \ D) := rt.Rset_mono hJsub hwJ
          have hdisj := rt.Rset_disjoint_sdiff D
          exact False.elim (Finset.disjoint_left.mp hdisj hD hmemID)
      | inr r =>
          have hwr : w = ⟨r.1, rt.Rset_subset_R D r.2⟩ :=
            (rt.mem_rootBlockIndex_inr D r w).mp hb
          have hrw : r = ⟨w.1, hD⟩ := by
            apply Subtype.ext
            exact (congrArg Subtype.val hwr).symm
          exact congrArg Sum.inr hrw
  · have hwR : w.1 ∈ rt.R := w.2
    have hwID : w.1 ∈ rt.Rset (rt.I \ D) := by
      have h := rt.Rset_union_sdiff D
      have hm : w.1 ∈ rt.Rset D ∪ rt.Rset (rt.I \ D) := by
        rw [h]
        exact hwR
      rcases Finset.mem_union.mp hm with hD' | hID
      · exact False.elim (hD hD')
      · exact hID
    have hmem : w.1 ∈ (rt.components D).biUnion (fun J => rt.Rset J) := by
      rw [← rt.Rset_sdiff_eq_biUnion_components D]
      exact hwID
    rcases Finset.mem_biUnion.mp hmem with ⟨J, hJ, hwJ⟩
    refine ⟨Sum.inl ⟨J, hJ⟩, ?_, ?_⟩
    · change w ∈ rt.rootBlockIndex D (Sum.inl ⟨J, hJ⟩)
      rw [rt.mem_rootBlockIndex_inl]
      exact hwJ
    · intro b hb
      cases b with
      | inl J' =>
          have hwJ' : w.1 ∈ rt.Rset J'.1 :=
            (rt.mem_rootBlockIndex_inl D J' w).mp hb
          have hJeq : J' = ⟨J, hJ⟩ := by
            apply Subtype.ext
            by_contra hne
            have hdisj := rt.Rset_disjoint_of_components J'.2 hJ hne
            exact False.elim (Finset.disjoint_left.mp hdisj hwJ' hwJ)
          exact congrArg Sum.inl hJeq
      | inr r =>
          have hwr : w = ⟨r.1, rt.Rset_subset_R D r.2⟩ :=
            (rt.mem_rootBlockIndex_inr D r w).mp hb
          have hwD : w.1 ∈ rt.Rset D := by
            have hval : w.1 = r.1 := congrArg Subtype.val hwr
            simpa [hval] using r.2
          exact False.elim (hD hwD)

/-- The roots in a block are equivalent to the roots adjacent to the
corresponding component. -/
noncomputable def rootBlockEquiv (J : Finset V) :
    ↥(rt.rootBlock J) ≃ ↥(rt.Rset J) where
  toFun x := ⟨x.1.1, (rt.mem_rootBlock).mp x.2⟩
  invFun y := ⟨⟨y.1, rt.Rset_subset_R J y.2⟩, by
    rw [rt.mem_rootBlock]
    exact y.2⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

/-- The parent in `I` of a root. -/
noncomputable def rootParent (r : ↥rt.R) : ↥rt.I :=
  let n := (rt.exists_unique_root_nbr r.2).choose
  ⟨n, by
    rw [rt.mem_I]
    intro hnR
    exact (rt.R_independent r.2 hnR) (rt.exists_unique_root_nbr r.2).choose_spec.1⟩

/-- Function spaces on a root block and on its root set are equivalent. -/
noncomputable def rootBlockFunEquiv (J : Finset V) :
    (↥(rt.Rset J) → U) ≃ (↥(rt.rootBlock J) → U) :=
  Equiv.arrowCongr (rt.rootBlockEquiv J).symm (Equiv.refl U)

lemma component_subset_I {D J : Finset V} (hJ : J ∈ rt.components D) :
    J ⊆ rt.I :=
  (rt.component_subset_I_sdiff hJ).trans Finset.sdiff_subset

/-- The distribution on each root block, given the inner map `x`. -/
noncomputable def blockDist (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    ∀ b : rt.BlockIndex D, FinProb (↥(rt.rootBlockIndex D b) → U) := by
  intro b
  cases b with
  | inl J =>
      let xJ : ↥J.1 → U := fun v => x ⟨v.1, rt.component_subset_I J.2 v.2⟩
      exact (K J.1 xJ).map (rt.rootBlockFunEquiv J.1).toFun
  | inr r =>
      exact (hostStep B hpos (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a)

/-- The root law given the inner map, obtained by transporting the product
of block distributions along the root-block partition. -/
noncomputable def rootLaw (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) : FinProb (↥rt.R → U) :=
  (FinProb.pi (rt.blockDist B hpos D K x)).map
    (LeafCondition.blockEquiv (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)).symm

/-- The joint law of `(X_I, W)`, generated by `Xlaw` and the root kernels. -/
noncomputable def phaseLaw (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Xlaw : FinProb (↥rt.I → U)) :
    FinProb ((↥rt.I → U) × (↥rt.R → U)) :=
  Xlaw.bind (fun x => (rt.rootLaw B hpos D K x).map (fun w => (x, w)))

lemma rootLaw_mass (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.rootLaw B hpos D K x).mass w =
      ∏ b : rt.BlockIndex D,
        (rt.blockDist B hpos D K x b).mass
          ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) w b) := by
  unfold rootLaw
  rw [FinProb.map_equiv_mass (p := FinProb.pi (rt.blockDist B hpos D K x))
    (e := (LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm)]
  rw [FinProb.pi_apply]
  simp [Equiv.symm_symm]

lemma phaseLaw_mass (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Xlaw : FinProb (↥rt.I → U)) (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.phaseLaw B hpos D K Xlaw).mass (x, w) =
      Xlaw.mass x * (rt.rootLaw B hpos D K x).mass w := by
  unfold phaseLaw
  rw [FinProb.bind_apply]
  have hsum : (∑ a : ↥rt.I → U, Xlaw.mass a *
        (FinProb.map (fun w' : ↥rt.R → U => (a, w'))
          (rt.rootLaw B hpos D K a)).mass (x, w)) =
      Xlaw.mass x * (FinProb.map (fun w' : ↥rt.R → U => (x, w'))
        (rt.rootLaw B hpos D K x)).mass (x, w) := by
    refine Fintype.sum_eq_single (M := ℝ) x ?_
    intro x' hx'
    have hmap0 : (FinProb.map (fun w' : ↥rt.R → U => (x', w'))
        (rt.rootLaw B hpos D K x')).mass (x, w) = 0 := by
      rw [FinProb.map_apply]
      refine Finset.sum_eq_zero fun w' _ => ?_
      have hne : (x', w') ≠ (x, w) := by
        intro h
        exact hx' (congrArg Prod.fst h)
      simp [hne]
    rw [hmap0, mul_zero]
  rw [hsum]
  have hmap : (FinProb.map (fun w' : ↥rt.R → U => (x, w'))
      (rt.rootLaw B hpos D K x)).mass (x, w) =
      (rt.rootLaw B hpos D K x).mass w := by
    rw [FinProb.map_apply]
    have hsum : (∑ a : ↥rt.R → U,
          if (x, a) = (x, w) then (rt.rootLaw B hpos D K x).mass a else 0) =
        (if (x, w) = (x, w) then (rt.rootLaw B hpos D K x).mass w else 0) := by
      refine Fintype.sum_eq_single (M := ℝ) w ?_
      intro w' hw'
      have hne : (x, w') ≠ (x, w) := by
        intro h
        exact hw' (Prod.mk.inj h).2
      simp [hne]
    rw [hsum]
    simp
  rw [hmap]

lemma phaseLaw_map_fst_mass (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Xlaw : FinProb (↥rt.I → U)) (x : ↥rt.I → U) :
  ((rt.phaseLaw B hpos D K Xlaw).map Prod.fst).mass x = Xlaw.mass x := by
  rw [FinProb.map_apply, Fintype.sum_prod_type]
  have hsum : (∑ x' : ↥rt.I → U, ∑ w : ↥rt.R → U,
        if (x', w).1 = x then (rt.phaseLaw B hpos D K Xlaw).mass (x', w) else 0) =
      (∑ w : ↥rt.R → U,
        if (x, w).1 = x then (rt.phaseLaw B hpos D K Xlaw).mass (x, w) else 0) := by
    refine Fintype.sum_eq_single (M := ℝ) x ?_
    intro x' hx'
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [hx']
  rw [hsum]
  simp_rw [rt.phaseLaw_mass]
  simp
  rw [← Finset.mul_sum, FinProb.sum_mass]
  ring

end LeafRootedTree

end LeafCondition
