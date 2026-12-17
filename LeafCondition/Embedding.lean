import LeafCondition.EmbeddingDefs
import Mathlib
import LeafCondition.PhaseLeafJointBound
import LeafCondition.Counterexample
import LeafCondition.BaseViaPhase
import LeafCondition.UnregisteredBound

/-! # The embedding proposition -/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

/-- **Proposition 2.8** of the paper (embedding proposition). -/
theorem proposition_2_8
    (rt : LeafRootedTree V) {lam : ℝ} (hlam : 1 < lam)
    (hadm : rt.IsAdmissible lam) (k : ℕ) (hk : 0 < k)
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ n0 : ℕ, ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (B : BipartiteHost W),
        B.IsNearRegular κ → n0 ≤ B.n →
        M0 ≤ (B.n : ℝ) * (B.p ^ lam) →
        HasClassPreservingCopy rt k B := by
  classical
  have hmain : ∀ m : ℕ, ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
      (rt : LeafRootedTree V'), rt.m = m →
      ∀ {lam : ℝ}, 1 < lam → rt.IsAdmissible lam →
      ∀ {k : ℕ}, 0 < k → ∀ {κ : ℝ}, 1 ≤ κ →
        EmbeddingProposition.{u, v} rt k κ lam := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro V' _ _ rt hrt lam hlam hadm k hk κ hκ
      by_cases hm1 : rt.m = 1
      · exact rt.proposition_2_8_of_m_eq_one_via_phase hm1 hlam hadm k hk κ hκ
      · have hmge : 1 < rt.m := by
          have hpos := rt.m_pos
          omega
        by_contra hnot
        have hnot' : ¬ ∃ n0 : ℕ, ∃ M0 : ℝ, 0 < M0 ∧
            ∀ (W : Type u) [Fintype W] [DecidableEq W] (B : BipartiteHost W),
              B.IsNearRegular κ → n0 ≤ B.n →
              M0 ≤ (B.n : ℝ) * (B.p ^ lam) → HasClassPreservingCopy rt k B := by
          simpa [EmbeddingProposition] using hnot
        obtain ⟨S⟩ := LeafCondition.exists_counterexampleSequence_of_not_proposition_2_8
          rt k κ lam hnot'
        have hind : ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
            (st : LeafRootedTree V'), st.m < rt.m → st.IsAdmissible lam →
            ∀ (K : ℕ), 0 < K → ∀ (κ' : ℝ), 1 ≤ κ' →
              EmbeddingProposition.{u, v} st K κ' lam := by
          intro V' _ _ st hlt hst K hK κ' hκ'
          exact ih st.m (by rwa [hrt] at hlt) V' st rfl hlam hst hK hκ'
        have hinit := rt.eventually_initialPhase S hlam hκ hmge.le
        obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hinit
        let f : ℕ → ℕ := fun n => n + N0
        let S' : CounterexampleSequence.{u} rt k κ lam :=
          S.subsequence f (fun n => by dsimp only [f]; omega)
        have hphase : ∀ n : ℕ, rt.IsPhase (S'.B n) (S'.hposAt n) (S'.hEAt n)
            rt.I (Finset.Subset.refl rt.I)
            (rt.initialKernel (S'.B n) (S'.hnAt n)) rt.initialH
            (1 / ((S'.B n).n : ℝ)) 1 (1 / 2) := by
          intro n
          have hpos_eq : S'.hposAt n = S.hposAt (n + N0) := by
            funext v
            exact Subsingleton.elim _ _
          have hE_eq : S'.hEAt n = S.hEAt (n + N0) :=
            Subsingleton.elim _ _
          have hn_eq : S'.hnAt n = S.hnAt (n + N0) :=
            Subsingleton.elim _ _
          have h := hN0 (n + N0) (by omega)
          rw [← hpos_eq, ← hE_eq, ← hn_eq] at h
          exact h
        let δ' : ℕ → ℝ := fun n => 1 / ((S'.B n).n : ℝ)
        have hδpos : ∀ n : ℕ, 0 < δ' n := by
          intro n
          dsimp only [δ']
          have hn : 0 < (S'.B n).n := S'.hnAt n
          have hnR : (0 : ℝ) < ((S'.B n).n : ℝ) := by exact_mod_cast hn
          positivity
        have hδ : Filter.Tendsto δ' Filter.atTop (nhds 0) := by
          simpa only [δ'] using rt.tendsto_initialDelta S'
        exact rt.phase_reduction_false S' hlam hκ hadm hind hk rt.I
          (Finset.Subset.refl rt.I)
          (fun n J => rt.initialKernel (S'.B n) (S'.hnAt n) J)
          (fun _ => rt.initialH)
          δ' 1 (1 / 2) (by norm_num) (by norm_num) hδpos hδ hphase
  exact hmain rt.m V rt rfl hlam hadm hk hκ

end LeafCondition
