import LeafCondition.TreeRestrict
import LeafCondition.TreeAtom
import LeafCondition.TreeMarginal
import LeafCondition.HostNu
import LeafCondition.ProbExtra

/-! # Atom bound on a connected induced subtree

This is part (v) of the tree-distribution lemma for a connected induced
subtree: the restriction of the random tree homomorphism to `S` is again a
random tree homomorphism, and its atom bound follows from `treeHomLaw_mass_le`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem treeHomLaw_induce_atom_le
    {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (S : Finset W) (hS : (H.induce (S : Set W)).IsTree)
    (hcard : 2 ≤ S.card) (hκ1 : 1 ≤ κ) (g : ↥(S : Set W) → V) :
    (treeHomLaw H hH colH hcolH B (B.deg_pos_of_nearRegular hNr)
        (B.edge_pos_of_nearRegular hNr hn)).prob
      (Finset.univ.filter (fun f : W → V =>
        (fun x : ↥(S : Set W) => f x.1) = g)) ≤
      2 * (κ : ℝ) ^ (S.card : ℝ) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((S.card : ℝ) - 1)) := by
  classical
  have hpos : ∀ v : V, 0 < LeafCondition.deg B.G v := B.deg_pos_of_nearRegular hNr
  have hE : 0 < ecard B.G := B.edge_pos_of_nearRegular hNr hn
  let p := treeHomLaw H hH colH hcolH B hpos hE
  let q := treeHomLaw (H.induce (S : Set W)) hS
    (fun x : ↥(S : Set W) => colH x.1)
    (by intro x y hxy; exact hcolH hxy) B hpos hE
  have hmap := treeHomLaw_map_induce H hH colH hcolH B hpos hE S hS
  have hprob : p.prob
      (Finset.univ.filter (fun f : W → V =>
        (fun x : ↥(S : Set W) => f x.1) = g)) = q.mass g := by
    have h1 : (p.map (fun f : W → V => fun x : ↥(S : Set W) => f x.1)).mass g =
        p.prob (Finset.univ.filter (fun f : W → V =>
          (fun x : ↥(S : Set W) => f x.1) = g)) := by
      rw [FinProb.map_apply, FinProb.prob, Finset.sum_filter]
    rw [← h1]
    have hmap' := congrArg (fun r => r.mass g) hmap
    simpa [p, q] using hmap'
  rw [hprob]
  have hcard' : 2 ≤ Fintype.card ↥(S : Set W) := by
    simpa [Fintype.card_coe] using hcard
  have hcard_eq : (Fintype.card ↥(S : Set W) : ℝ) = (S.card : ℝ) := by
    have h : Fintype.card ↥(S : Set W) = S.card := by
      simpa using (Fintype.card_coe S)
    exact_mod_cast h
  have h := treeHomLaw_mass_le (H.induce (S : Set W)) hS
    (fun x : ↥(S : Set W) => colH x.1)
    (by intro x y hxy; exact hcolH hxy) B hNr hn hcard' hκ1 g
  simpa [q, hcard_eq] using h

set_option maxHeartbeats 1000000 in
/-- The `|S| = 1` case of the subtree atom bound: a single vertex has
degree-weighted marginal at most `2κ / n`. -/
theorem treeHomLaw_singleton_atom_le
    {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (S : Finset W) (hS : S.card = 1) (g : ↥(S : Set W) → V) :
    (treeHomLaw H hH colH hcolH B (B.deg_pos_of_nearRegular hNr)
        (B.edge_pos_of_nearRegular hNr hn)).prob
      (Finset.univ.filter (fun f : W → V =>
        (fun x : ↥(S : Set W) => f x.1) = g)) ≤
      2 * κ / (B.n : ℝ) := by
  classical
  obtain ⟨r, hS_eq⟩ := Finset.card_eq_one.mp hS
  have hrS : r ∈ S := by
    rw [hS_eq]
    simp
  have hpos : ∀ v : V, 0 < LeafCondition.deg B.G v := B.deg_pos_of_nearRegular hNr
  have hE : 0 < ecard B.G := B.edge_pos_of_nearRegular hNr hn
  have hev : (Finset.univ.filter (fun f : W → V =>
        (fun x : ↥(S : Set W) => f x.1) = g)) =
      Finset.univ.filter (fun f : W → V => f r = g ⟨r, hrS⟩) := by
    apply Finset.ext
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h' := congrFun h ⟨r, hrS⟩
      simpa using h'
    · intro h
      funext x
      have hx : x.1 = r := by
        have hmem : x.1 ∈ ({r} : Finset W) := by
          rw [← hS_eq]
          exact x.2
        simpa using hmem
      have hx' : x = ⟨r, hrS⟩ := Subtype.ext hx
      rw [hx']
      simpa using h
  rw [hev]
  have hroot := treeHomLaw_root_marginal H hH colH hcolH B hpos hE r (g ⟨r, hrS⟩)
  rw [hroot]
  have hnu := B.nu_le hNr hn (g ⟨r, hrS⟩)
  by_cases hc : B.colour (g ⟨r, hrS⟩) = colH r
  · rw [if_pos hc]
    exact hnu
  · rw [if_neg hc]
    have hκpos : 0 < κ := hNr.1
    have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
    exact le_of_lt (div_pos (mul_pos zero_lt_two hκpos) hnR)

end LeafCondition
