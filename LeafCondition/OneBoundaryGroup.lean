import LeafCondition.OneBoundaryPacking
import LeafCondition.Registration

/-!
# Counting bad copies in a registration group

A registration group is a `K`-fold class copy of the smaller tree.  The copies
of an inner vertex are pairwise distinct, so the number of copies whose
`V`-interior meets a forbidden set `F` is at most `|Inner| * |F|`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace LeafRootedTree

variable {V' : Type*} [Fintype V'] [DecidableEq V']
variable (st : LeafRootedTree V')

/-- The set of copy indices whose `V`-interior meets `F`. -/
noncomputable def interiorBadIndices (K : ℕ) (φ : st.BlowupVertex K → W)
    (F : Finset W) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K =>
    ∃ v : st.Inner, φ (Sum.inr (i, v)) ∈ F)

/-- The number of bad copy indices is at most `|Inner| * |F|`. -/
lemma interiorBadIndices_card_le (K : ℕ) (φ : st.BlowupVertex K → W)
    (hφinj : Function.Injective φ) (F : Finset W) :
    (st.interiorBadIndices K φ F).card ≤ Fintype.card st.Inner * F.card := by
  classical
  let B : st.Inner → Finset (Fin K) := fun v =>
    Finset.univ.filter (fun i : Fin K => φ (Sum.inr (i, v)) ∈ F)
  have hBad : st.interiorBadIndices K φ F = Finset.univ.biUnion B := by
    ext i
    simp only [interiorBadIndices, B, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion]
  have hcard : ∀ v : st.Inner, (B v).card ≤ F.card := by
    intro v
    refine Finset.card_le_card_of_injOn (fun i : Fin K => φ (Sum.inr (i, v))) ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i1 _ i2 _ h
      have hsum : Sum.inr (i1, v) = Sum.inr (i2, v) := hφinj h
      exact (Prod.mk.inj (Sum.inr.inj hsum)).1
  calc
    (st.interiorBadIndices K φ F).card
        = (Finset.univ.biUnion B).card := by rw [hBad]
    _ ≤ ∑ v : st.Inner, (B v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v : st.Inner, F.card := Finset.sum_le_sum (fun v _ => hcard v)
    _ = Fintype.card st.Inner * F.card := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- The groups at `x` whose non-reference roots meet `F` contribute at most
`|F| * ε * d` reference edges. -/
lemma badGroups_load_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W))
    (hLoad : st.LoadBound B K rstar ε G) (F : Finset W) (x : W) :
    (K : ℝ) *
        ((G.filter (fun φ =>
          st.refImage K rstar φ = x ∧
            (st.nonRefRoots K rstar φ ∩ F).Nonempty)).card : ℝ) ≤
      (F.card : ℝ) * (ε * B.avgDegree) := by
  classical
  let Bad : Finset (st.BlowupVertex K → W) :=
    G.filter (fun φ =>
      st.refImage K rstar φ = x ∧ (st.nonRefRoots K rstar φ ∩ F).Nonempty)
  have hload_cast : ∀ z : W, (st.load K rstar G x z : ℝ) =
      ∑ φ ∈ G, (if st.refImage K rstar φ = x ∧
          z ∈ st.nonRefRoots K rstar φ then (K : ℝ) else 0) := by
    intro z
    unfold load
    push_cast
    apply Finset.sum_congr rfl
    intro φ _
    split_ifs <;> simp
  have hlower : (K : ℝ) * (Bad.card : ℝ) ≤
      ∑ z ∈ F, (st.load K rstar G x z : ℝ) := by
    have hBad_sub : Bad ⊆ G := Finset.filter_subset _ _
    calc
      (K : ℝ) * (Bad.card : ℝ) = ∑ φ ∈ Bad, (K : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ φ ∈ Bad, (K : ℝ) *
            ((st.nonRefRoots K rstar φ ∩ F).card : ℝ) := by
        apply Finset.sum_le_sum
        intro φ hφ
        have hne : (st.nonRefRoots K rstar φ ∩ F).Nonempty :=
          (Finset.mem_filter.mp hφ).2.2
        have hpos : (1 : ℝ) ≤ ((st.nonRefRoots K rstar φ ∩ F).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne
        simpa using mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg K)
      _ = ∑ φ ∈ Bad, ∑ z ∈ F,
            (if st.refImage K rstar φ = x ∧
              z ∈ st.nonRefRoots K rstar φ then (K : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro φ hφ
        have href : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφ).2.1
        have hfilter : (F.filter (fun z => z ∈ st.nonRefRoots K rstar φ)) =
            st.nonRefRoots K rstar φ ∩ F := by
          ext z
          simp [Finset.mem_inter, and_comm]
        calc
          (K : ℝ) * ((st.nonRefRoots K rstar φ ∩ F).card : ℝ)
              = ∑ z ∈ F.filter (fun z => z ∈ st.nonRefRoots K rstar φ),
                  (K : ℝ) := by
                rw [hfilter, Finset.sum_const, nsmul_eq_mul]
                ring
          _ = ∑ z ∈ F,
                (if z ∈ st.nonRefRoots K rstar φ then (K : ℝ) else 0) := by
                rw [Finset.sum_filter]
          _ = ∑ z ∈ F,
                (if st.refImage K rstar φ = x ∧
                  z ∈ st.nonRefRoots K rstar φ then (K : ℝ) else 0) := by
                apply Finset.sum_congr rfl
                intro z _
                by_cases hz : z ∈ st.nonRefRoots K rstar φ <;> simp [href, hz]
      _ ≤ ∑ φ ∈ G, ∑ z ∈ F,
            (if st.refImage K rstar φ = x ∧
              z ∈ st.nonRefRoots K rstar φ then (K : ℝ) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hBad_sub ?_
        intro φ _ _
        apply Finset.sum_nonneg
        intro z _
        split_ifs <;> positivity
      _ = ∑ z ∈ F, (st.load K rstar G x z : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [hload_cast z]
  have hupper : ∑ z ∈ F, (st.load K rstar G x z : ℝ) ≤
      (F.card : ℝ) * (ε * B.avgDegree) := by
    calc
      ∑ z ∈ F, (st.load K rstar G x z : ℝ)
          ≤ ∑ _z ∈ F, (ε * B.avgDegree) :=
            Finset.sum_le_sum (fun z _ => hLoad x z)
      _ = (F.card : ℝ) * (ε * B.avgDegree) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans hlower hupper

end LeafRootedTree

end LeafCondition
