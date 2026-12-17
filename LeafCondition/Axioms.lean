import LeafCondition.Regular
import LeafCondition.Basic
import Mathlib

/-!
# External inputs

The only external result used in the formalisation of Theorem 1.3 is the
regularisation lemma of Conlon–Janzer–Lee, cited as Lemma 2.3 in the paper
(and Lemma 2.3 in [CJL21]).  It is recorded here as an explicit axiom.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

/-- Regularisation lemma of Conlon–Janzer–Lee, cited as Lemma 2.3 in the paper.

For `0 < η < 1` and `c₀ > 0` there is `κ` such that every sufficiently large
graph `G₀` on `N` vertices with `e(G₀) ≥ c₀ N^{1+η}` has a bipartite
`κ`-near-regular subgraph `B` (represented here by an edge-preserving
injection into `G₀`) with
`n ≥ N^{(η-η²)/(4+4η)}`, `e(B) ≥ (c₀/10) n^{1+η}`. -/
axiom regularisation
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {c0 : ℝ}, 0 < c0 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ G0 : SimpleGraph (Fin N),
        c0 * (N : ℝ) ^ (1 + η) ≤ (ecard G0 : ℝ) →
          ∃ (n : ℕ) (B : BipartiteHost (Fin n)) (ι : Fin n ↪ Fin N),
            (∀ x y : Fin n, B.G.Adj x y → G0.Adj (ι x) (ι y)) ∧
            (N : ℝ) ^ ((η - η ^ 2) / (4 + 4 * η)) ≤ (n : ℝ) ∧
            (c0 / 10) * (n : ℝ) ^ (1 + η) ≤ (ecard B.G : ℝ) ∧
            B.IsNearRegular κ

end LeafCondition
