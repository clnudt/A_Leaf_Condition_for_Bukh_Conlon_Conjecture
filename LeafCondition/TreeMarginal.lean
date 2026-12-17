import LeafCondition.TreeLaw
import Mathlib

/-!
# Root marginals of the random tree-homomorphism law

The one-vertex marginal of `treeHomLaw` is the degree-weighted distribution
on the appropriate host class.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

lemma treeHomLaw_root_marginal (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v) (B : BipartiteHost V)
    (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G) (r : W) (a : V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
      (Finset.univ.filter (fun f : W → V => f r = a)) =
      if B.colour a = colH r then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0 := by
  classical
  have hsum : (∑ f ∈ Finset.univ.filter (fun f : W → V => f r = a),
      treeHomMass H colH B f) = rootSum H colH B r a := by
    unfold rootSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold treeHomMass
    by_cases hclass : IsClassHom H colH B f
    · by_cases hfa : f r = a <;> simp [hclass, hfa]
    · simp [hclass]
  have hmarg : (treeHomLaw H hH colH hcolH B hpos hE).prob
      (Finset.univ.filter (fun f : W → V => f r = a))
      = rootSum H colH B r a / (ecard B.G : ℝ) := by
    unfold FinProb.prob
    have hfun : ∀ f : W → V,
        (treeHomLaw H hH colH hcolH B hpos hE).mass f =
          treeHomMass H colH B f / (ecard B.G : ℝ) := by
      intro f
      rfl
    rw [Finset.sum_congr rfl (fun f _ => hfun f)]
    calc
      (∑ f ∈ Finset.univ.filter (fun f : W → V => f r = a),
          treeHomMass H colH B f / (ecard B.G : ℝ))
          = (∑ f ∈ Finset.univ.filter (fun f : W → V => f r = a),
              treeHomMass H colH B f) / (ecard B.G : ℝ) := by
                rw [Finset.sum_div]
      _ = rootSum H colH B r a / (ecard B.G : ℝ) := by rw [hsum]
  rw [hmarg]
  by_cases ha : B.colour a = colH r
  · rw [if_pos ha]
    have hroot := rootSum_eq_of_card V (Fintype.card W) W H hH colH hcolH B hpos r a rfl ha
    rw [hroot]
  · rw [if_neg ha]
    have hzero : rootSum H colH B r a = 0 := by
      unfold rootSum
      apply Finset.sum_eq_zero
      intro f _
      have hnot : ¬ (IsClassHom H colH B f ∧ f r = a) := by
        rintro ⟨hf, hfa⟩
        apply ha
        have hcol : B.colour (f r) = colH r := hf.1 r
        rw [hfa] at hcol
        exact hcol
      simp [hnot]
    rw [hzero]
    simp

end LeafCondition
