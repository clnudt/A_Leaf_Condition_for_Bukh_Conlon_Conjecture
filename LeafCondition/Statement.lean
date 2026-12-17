import LeafCondition.Balance
import LeafCondition.MainDeduction
import Mathlib

/-!
# Statement of Theorem 1.3

`SimpleGraph.extremalNumber` is Mathlib's Turán number.  The theorem below is
the exact asymptotic statement of Theorem 1.3 of the current manuscript.
-/

namespace LeafCondition

open Asymptotics Filter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1.3** of *A leaf condition for the Bukh–Conlon conjecture*.
Let `(T,R)` be a balanced rooted tree whose root set is precisely its leaf set.
If every non-root vertex has at least two root neighbours, then for every fixed
positive integer `k`,
`ex(n, T_R^k) = O_{T,k}(n^{2 - 1/ρ})`. -/
theorem theorem_1_3 (rt : LeafRootedTree V)
    (hbal : rt.Balanced)
    (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) :
    ∀ k : ℕ, 0 < k →
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (rt.blowup k) : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2 - 1 / rt.rho)) := by
  exact theorem_1_3_deduction rt hbal hdeg

end LeafCondition
