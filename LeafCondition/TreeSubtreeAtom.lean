import LeafCondition.TreeRestrict
import LeafCondition.TreeAtom
import LeafCondition.TreeMarginal
import LeafCondition.ProbExtra
import Mathlib

/-!
# Atom bounds for connected induced subtrees

Combine the marginal law of a connected induced subtree with the pointwise
atom bound to obtain Lemma 2.4(v) of the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- Probability that the restriction to `S` is a given `ψ`, expressed as the
mass of `ψ` under the induced law. -/
lemma treeHomLaw_prob_restrict_eq (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (S : Finset W) (hS : (H.induce (S : Set W)).IsTree)
    (ψ : ↥(S : Set W) → V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter
          (fun f : W → V => (fun x : ↥(S : Set W) => f x.1) = ψ)) =
      (treeHomLaw (H.induce (S : Set W)) hS
        (fun x : ↥(S : Set W) => colH x.1)
        (by intro x y hxy; exact hcolH hxy) B hpos hE).mass ψ := by
  classical
  have hmap := treeHomLaw_map_induce H hH colH hcolH B hpos hE S hS
  have hm := congrArg (fun p : FinProb (↥(S : Set W) → V) => p.mass ψ) hmap
  have hprob := FinProb.prob_filter_eq_map_mass
    (treeHomLaw H hH colH hcolH B hpos hE)
    (fun f : W → V => fun x : ↥(S : Set W) => f x.1) ψ
  rw [hprob]
  exact hm

/-- The one-vertex atom bound, used separately because the all-degree bound
assumes the tree has at least two vertices. -/
lemma treeHomLaw_mass_le_one (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (hcard1 : Fintype.card W = 1) (f : W → V) :
    (treeHomLaw H hH colH hcolH B hpos hE).mass f ≤
      2 * (κ : ℝ) / (B.n : ℝ) := by
  classical
  obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.mp hcard1
  have hEcard : ecard H = 0 := by
    have h := tree_ecard_add_one H hH
    omega
  have hsum : (∑ w : W, deg H w) = 0 := by
    rw [sum_deg_eq_two_mul_ecard, hEcard]
  have hdeg0 : ∀ w : W, deg H w = 0 := by
    intro w
    have hle : deg H w ≤ ∑ x : W, deg H x := by
      exact Finset.single_le_sum (fun x _ => Nat.zero_le (deg H x)) (Finset.mem_univ w)
    omega
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hEpos : 0 < ecard B.G := hE
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hEpos
  have hκpos : 0 < κ := by linarith
  have hrb := B.nearRegular_degreeBounds hNr hn
  have hraw : rawWeight H B f = (deg B.G (f w0) : ℝ) := by
    unfold rawWeight
    have hpow : ∀ w : W, (1 : ℤ) - (deg H w : ℤ) = 1 := by
      intro w
      rw [hdeg0 w]
      norm_num
    simp_rw [hpow, zpow_one]
    have hprod : (∏ w : W, (deg B.G (f w) : ℝ)) =
        ∏ _w : W, (deg B.G (f w0) : ℝ) := by
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hw0 w]
    rw [hprod, Finset.prod_const, Finset.card_univ, hcard1]
    simp
  have hmass : (treeHomLaw H hH colH hcolH B hpos hE).mass f =
      treeHomMass H colH B f / (ecard B.G : ℝ) := rfl
  have hbound : treeHomMass H colH B f ≤ κ * B.avgDegree := by
    unfold treeHomMass
    split_ifs with hclass
    · rw [hraw]
      exact (hrb (f w0)).2
    · exact mul_nonneg (le_of_lt hκpos) (le_of_lt hdpos)
  have hre : (1 / (ecard B.G : ℝ)) = 2 / ((B.n : ℝ) * B.avgDegree) := by
    rw [BipartiteHost.avgDegree]
    field_simp [ne_of_gt hnR]
  rw [hmass]
  calc
    treeHomMass H colH B f / (ecard B.G : ℝ)
        = treeHomMass H colH B f * (1 / (ecard B.G : ℝ)) := by ring
    _ ≤ (κ * B.avgDegree) * (1 / (ecard B.G : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (κ * B.avgDegree) * (2 / ((B.n : ℝ) * B.avgDegree)) := by rw [hre]
    _ = 2 * (κ : ℝ) / (B.n : ℝ) := by
          field_simp [ne_of_gt hnR, ne_of_gt hdpos]

/-- Lemma 2.4(v): the atom bound for a connected induced subtree. -/
theorem treeHomLaw_subtree_atom_le (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (S : Finset W) (hS : (H.induce (S : Set W)).IsTree)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (ψ : ↥(S : Set W) → V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter
          (fun f : W → V => (fun x : ↥(S : Set W) => f x.1) = ψ)) ≤
      2 * (κ : ℝ) ^ (Fintype.card ↥(S : Set W) : ℝ) /
        ((B.n : ℝ) *
          (B.avgDegree : ℝ) ^ ((Fintype.card ↥(S : Set W) : ℝ) - 1)) := by
  classical
  rw [treeHomLaw_prob_restrict_eq H hH colH hcolH B hpos hE S hS ψ]
  by_cases hcard : 2 ≤ Fintype.card ↥(S : Set W)
  · exact treeHomLaw_mass_le (H.induce (S : Set W)) hS
      (fun x : ↥(S : Set W) => colH x.1)
      (by intro x y hxy; exact hcolH hxy) B hNr hn hcard hκ1 ψ
  · have hcardle : Fintype.card ↥(S : Set W) ≤ 1 := by omega
    have hne : Nonempty ↥(S : Set W) := hS.connected.nonempty
    have hcardpos : 0 < Fintype.card ↥(S : Set W) :=
      Fintype.card_pos_iff.mpr hne
    have hcard1 : Fintype.card ↥(S : Set W) = 1 := by omega
    have hbound := treeHomLaw_mass_le_one (H.induce (S : Set W)) hS
      (fun x : ↥(S : Set W) => colH x.1)
      (by intro x y hxy; exact hcolH hxy) B hpos hE hNr hn hκ1 hcard1 ψ
    have hcardR : ((Fintype.card ↥(S : Set W) : ℕ) : ℝ) = 1 := by
      exact_mod_cast hcard1
    have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
    have hrhs :
        2 * (κ : ℝ) ^ (Fintype.card ↥(S : Set W) : ℝ) /
            ((B.n : ℝ) *
              (B.avgDegree : ℝ) ^ ((Fintype.card ↥(S : Set W) : ℝ) - 1)) =
          2 * (κ : ℝ) / (B.n : ℝ) := by
      rw [hcardR]
      simp [Real.rpow_one]
    rw [hrhs]
    exact hbound

end LeafCondition
