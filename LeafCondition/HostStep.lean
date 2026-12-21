import LeafCondition.TreeLaw
import LeafCondition.HostBounds
import LeafCondition.ProbExtra
import Mathlib

/-!
# The simple random walk on a bipartite host

The transition kernel `a ↦ uniform neighbour of a` is used to analyse the
law of a random tree homomorphism along a path.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- One step of the simple random walk on the host: from `a`, choose a
neighbour uniformly. -/
noncomputable def hostStep (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (a : U) : FinProb U where
  mass b := if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0
  nonneg b := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    classical
    have hdegpos : (0 : ℝ) < (deg B.G a : ℝ) := by exact_mod_cast hpos a
    have h1 : (∑ b : U, if B.G.Adj a b then (1 / (deg B.G a : ℝ)) else 0)
        = (∑ b : U, if B.G.Adj b a then (1 / (deg B.G a : ℝ)) else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [SimpleGraph.adj_comm]
    rw [h1, sum_ite_adj B a (1 / (deg B.G a : ℝ))]
    field_simp [ne_of_gt hdegpos]

lemma hostStep_apply (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (a b : U) :
    (hostStep B hpos a).mass b =
      if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0 := rfl

lemma hostStep_mass_le (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (a b : U) :
    (hostStep B hpos a).mass b ≤ κ / B.avgDegree := by
  classical
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hκpos : 0 < κ := hNr.1
  have hbounds := B.nearRegular_degreeBounds hNr hn
  have hdegpos : 0 < (deg B.G a : ℝ) := by exact_mod_cast hpos a
  have hmin : B.avgDegree / κ ≤ (deg B.G a : ℝ) := (hbounds a).1
  have hsmallpos : 0 < B.avgDegree / κ := div_pos hdpos hκpos
  have hrec : 1 / (deg B.G a : ℝ) ≤ 1 / (B.avgDegree / κ) :=
    one_div_le_one_div_of_le hsmallpos hmin
  have heq : 1 / (B.avgDegree / κ) = κ / B.avgDegree := by
    field_simp [ne_of_gt hdpos, ne_of_gt hκpos]
  have hbound : 1 / (deg B.G a : ℝ) ≤ κ / B.avgDegree := by
    simpa [heq] using hrec
  rw [hostStep_apply]
  by_cases hab : B.G.Adj a b
  · simpa [hab] using hbound
  · simp [hab]
    exact div_nonneg (le_of_lt hκpos) (le_of_lt hdpos)

/-- After one random-walk step every atom is at most `κ / d`. -/
lemma walk_step_mass_le (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (p : FinProb U) (b : U) :
    (p.bind (hostStep B hpos)).mass b ≤ κ / B.avgDegree :=
  FinProb.bind_mass_le p (hostStep B hpos) (fun a b => hostStep_mass_le B hpos hNr hn a b) b

/-- The endpoint distribution of a simple random walk of length `n` starting
at `a`. -/
noncomputable def hostWalk (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) :
    ℕ → U → FinProb U
  | 0, a => FinProb.pure a
  | n + 1, a => (hostWalk B hpos n a).bind (hostStep B hpos)

lemma hostWalk_succ (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (n : ℕ) (a : U) :
    hostWalk B hpos (n + 1) a =
      (hostWalk B hpos n a).bind (hostStep B hpos) := rfl

lemma hostWalk_mass_le (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    {n : ℕ} (hnpos : 1 ≤ n) (a b : U) :
    (hostWalk B hpos n a).mass b ≤ κ / B.avgDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [hostWalk_succ]
  exact walk_step_mass_le B hpos hNr hn (hostWalk B hpos m a) b

end LeafCondition
