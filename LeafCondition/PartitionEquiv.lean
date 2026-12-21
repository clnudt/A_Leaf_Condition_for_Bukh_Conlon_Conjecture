import Mathlib

/-!
# Equivalences from partitions

If a finite set of roots is partitioned into blocks, functions on the union of
the blocks are equivalent to dependent families of functions on each block.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {R ι U : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

section Partition

variable (block : ι → Finset R) (hcover : ∀ r : R, ∃! i : ι, r ∈ block i)

/-- The unique block containing a root. -/
noncomputable def blockOf (r : R) : ι :=
  (hcover r).choose

lemma mem_blockOf (r : R) : r ∈ block (blockOf block hcover r) :=
  (hcover r).choose_spec.1

lemma eq_blockOf {r : R} {i : ι} (hi : r ∈ block i) :
    i = blockOf block hcover r :=
  (hcover r).choose_spec.2 i hi

/-- The equivalence between roots and the sigma type of their blocks. -/
noncomputable def sigmaEquiv : R ≃ Σ i : ι, ↥(block i) where
  toFun r := ⟨blockOf block hcover r, ⟨r, mem_blockOf block hcover r⟩⟩
  invFun x := x.2.1
  left_inv r := rfl
  right_inv x := by
    rcases x with ⟨i, r, hr⟩
    have hi : blockOf block hcover r = i := (eq_blockOf block hcover hr).symm
    subst hi
    rfl

/-- Functions on `R` are equivalent to dependent families of functions on the
blocks. -/
noncomputable def blockEquiv : (R → U) ≃ (∀ i : ι, (↥(block i) → U)) :=
  (Equiv.arrowCongr (sigmaEquiv block hcover) (Equiv.refl U)).trans
    (Equiv.piCurry (fun _ _ => U))

@[simp] lemma blockEquiv_apply (f : R → U) (i : ι) :
    blockEquiv block hcover f i = fun r : ↥(block i) => f r.1 := rfl

@[simp] lemma blockEquiv_symm_apply (g : ∀ i : ι, (↥(block i) → U)) (r : R) :
    (blockEquiv block hcover).symm g r =
      g (blockOf block hcover r) ⟨r, mem_blockOf block hcover r⟩ := rfl

end Partition

end LeafCondition
