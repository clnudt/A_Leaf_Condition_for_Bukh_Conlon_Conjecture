import LeafCondition.TerminalPhase
import LeafCondition.PhaseAcceptedOldBound

/-! # Terminal phase contradiction and subsequences

At the terminal phase \(D=\varnothing\), `TerminalPhase.terminalPhaseCopy`
turns the phase data (and the packing condition, which holds eventually
because \(\delta_n\to0\)) into a copy, contradicting `S.noCopy`.

We also record the reindexing of a counterexample sequence along a
subsequence, which is needed when iterating the phase step.
-/

namespace LeafCondition

variable {V : Type v} [Fintype V] [DecidableEq V]

/-- Reindex a counterexample sequence along a subsequence `f` with `j ≤ f j`. -/
noncomputable def CounterexampleSequence.subsequence
    {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (f : ℕ → ℕ) (hle : ∀ j : ℕ, j ≤ f j) :
    CounterexampleSequence.{u} rt k κ lam where
  W := fun j => S.W (f j)
  instF := fun j => S.instF (f j)
  instD := fun j => S.instD (f j)
  B := fun j => S.B (f j)
  nearRegular := fun j => S.nearRegular (f j)
  n_ge := fun j => by
    have h1 : j + 1 ≤ f j + 1 := Nat.succ_le_succ (hle j)
    have h2 : f j + 1 ≤ (S.B (f j)).n := S.n_ge (f j)
    exact le_trans h1 h2
  p_lam := fun j => by
    have h1 : ((j : ℝ) + 1) ≤ ((f j : ℝ) + 1) := by
      exact_mod_cast Nat.succ_le_succ (hle j)
    have h2 : ((f j : ℝ) + 1) ≤
        (S.B (f j)).n * ((S.B (f j)).p ^ lam) := S.p_lam (f j)
    exact le_trans h1 h2
  noCopy := fun j => S.noCopy (f j)

namespace LeafRootedTree

open Filter
open scoped Topology

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 2000000 in
theorem terminal_phase_contradiction
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ) (hτ : 0 < τ)
    (hδpos : ∀ n : ℕ, 0 < δ n)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) ∅
      (Finset.empty_subset rt.I) (Kfun n) (h n) (δ n) τ c0)
    (hk : 0 < k) : False := by
  let A : ℝ := (Fintype.card ↥rt.I : ℝ) ^ 2 * (k : ℝ) +
    (Fintype.card ↥rt.I : ℝ) * (rt.R.card : ℝ)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hδA : Filter.Tendsto (fun n : ℕ => δ n * A) Filter.atTop (𝓝 0) := by
    simpa using hδ.mul_const A
  have hev : ∀ᶠ n : ℕ in Filter.atTop, δ n * A < τ :=
    (tendsto_order.1 hδA).2 τ hτ
  obtain ⟨n, hn⟩ := hev.exists
  have hpack : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ n * (k : ℝ) +
      (Fintype.card ↥rt.I : ℝ) * δ n * (rt.R.card : ℝ) ≤ τ := by
    have hArith : δ n * A =
        (Fintype.card ↥rt.I : ℝ) ^ 2 * δ n * (k : ℝ) +
          (Fintype.card ↥rt.I : ℝ) * δ n * (rt.R.card : ℝ) := by
      dsimp only [A]
      ring
    rw [hArith] at hn
    exact le_of_lt hn
  exact S.noCopy n (rt.terminalPhaseCopy (S.B n) (S.hposAt n) (S.hEAt n)
    (Kfun n) (h n) (δ n) τ c0 k (hphase n) hk (hδpos n) hpack)

end LeafRootedTree

end LeafCondition
