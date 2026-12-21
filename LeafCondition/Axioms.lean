import LeafCondition.Regular
import LeafCondition.Basic
import Mathlib

/-!
# External inputs

The only external result used in the formalisation of Theorem 1.3 is the exact
regularisation theorem of Chakraborti–Janzer–Methuku–Montgomery
([CJMM26], Theorem 1.15), in the bipartite form used in the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

/-- Exact regularisation theorem of Chakraborti–Janzer–Methuku–Montgomery
([CJMM26], Theorem 1.15), in the bipartite form used in the paper.

For `0 < η < 1` there is `β > 0` such that for every `c₀ > 0` and all
sufficiently large `N`, every graph `G₀` on `N` vertices with
`e(G₀) ≥ c₀ N^{1+η}` contains a bipartite `d`-regular subgraph `B` (represented
here by an edge-preserving injection into `G₀`) with `n ≥ N^β` and
`e(B) ≥ β c₀ n^{1+η}`.  The predicate `B.IsNearRegular 1` expresses that all
degrees of `B` are equal and positive. -/
axiom exact_regularisation
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ β : ℝ, 0 < β ∧ ∀ {c0 : ℝ}, 0 < c0 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ G0 : SimpleGraph (Fin N),
        c0 * (N : ℝ) ^ (1 + η) ≤ (ecard G0 : ℝ) →
          ∃ (n : ℕ) (B : BipartiteHost (Fin n)) (ι : Fin n ↪ Fin N),
            (∀ x y : Fin n, B.G.Adj x y → G0.Adj (ι x) (ι y)) ∧
            (N : ℝ) ^ β ≤ (n : ℝ) ∧
            β * c0 * (n : ℝ) ^ (1 + η) ≤ (ecard B.G : ℝ) ∧
            B.IsNearRegular 1

end LeafCondition
