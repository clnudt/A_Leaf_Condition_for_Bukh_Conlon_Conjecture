import LeafCondition.PhaseAcceptedStep
import LeafCondition.PhaseAcceptedAuto
import LeafCondition.PhaseStepLimits

/-! # Maximal admissible sets for the acceptance-support event under the
unweighted extended law

This is the form of Lemma 4.1 needed by the project's kernel update
(`newPhase_isPhase_of_unselected`), which uses the unweighted extended law and
the acceptance-support event `acceptanceEvent`.  The empty-set lower bound is
obtained from the accepted-mass lower bound of the good event.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
theorem exists_subsequence_maximal_unselected_support_auto {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 0 < κ)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f j)).prob
            (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
                r1 r2 (f j)).prob
                (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
                  D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
                  Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)) ∩
                  Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L : ℝ := ε * ((c0 - 2 * ε) * τ ^ s)
  have hLpos : 0 < L := by
    have hτ : 0 < τ := (hphase 0).1
    positivity
  let A : ℝ := (Fintype.card (rt.PairIndex D) : ℝ) +
    (Fintype.card (rt.OldLIndex D) : ℝ)
  let B : ℝ := (Fintype.card (rt.NewRootLIndex D) : ℝ) +
    ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
    (Fintype.card (rt.NewRootPairIndex D) : ℝ)
  let C : ℝ := 2 * (Fintype.card V : ℝ) + 1
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    apply add_nonneg
    · apply add_nonneg
      · exact Nat.cast_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hColl := eventually_collision_bracket_lt (δ := δ)
    (d := fun n => (S.B n).avgDegree) (τ := τ) (κ := κ)
    ((hphase 0).1) hκ hδ (fun n => S.avgDegree_ge hlam n)
    (A := A) (B := B) (C := C) hA0 hB0 hC0
    (L := L / 2) (by linarith)
  have hColl' : ∀ᶠ n : ℕ in Filter.atTop,
      rt.phaseCollisionBracketAt S D δ τ n < L / 2 := by
    filter_upwards [hColl] with n hn
    exact hn
  have hprob_n : ∀ n : ℕ, rt.phaseCollisionBracketAt S D δ τ n < L / 2 →
      L / 2 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 n).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    intro n hn
    let Lset : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → S.W n) :=
      (rt.phaseEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) τ ∩
        rt.goodEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU yI hyB
          (h n) τ ε).image (rt.phaseCoords D hDI)
    let Good : Finset (rt.ExtSample (S.W n) Uset yI) :=
      rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
          (S.hEAt n) (Kfun n) hU yI hyB (h n) τ ε ∩
        rt.comparisonEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU
          uI yI huU hyB ε
    have hgood : L / 2 ≤ rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
        huU hyB r1 r2 (S.hnAt n) Lset
        (Good ∩ rt.embeddingEvent (S.B n) Uset yI) := by
      simpa only [L, s, Lset, Good] using
        rt.liftedAcceptedMass_goodEvent_ge_of_collision S D hDI Kfun h δ τ c0
          hphase hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 n ε hε hc02 hn
    have hgood_le_prob : rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
        huU hyB r1 r2 (S.hnAt n) Lset
        (Good ∩ rt.embeddingEvent (S.B n) Uset yI) ≤
        (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
          (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
          (Good ∩ rt.embeddingEvent (S.B n) Uset yI) :=
      rt.liftedAcceptedMass_le_prob (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
        (S.hnAt n) Lset (Good ∩ rt.embeddingEvent (S.B n) Uset yI)
    have hsub : (Good ∩ rt.embeddingEvent (S.B n) Uset yI) ⊆
        rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB := by
      intro x hx
      rw [Finset.mem_inter] at hx
      obtain ⟨hxGood, hxEmb⟩ := hx
      rw [Finset.mem_inter] at hxGood
      obtain ⟨hxLift, hxComp⟩ := hxGood
      have hxPhase : x.1 ∈ rt.phaseEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
          (Kfun n) (h n) τ := by
        have h := (rt.mem_liftedPhaseGoodEvent (D := D) (hDI := hDI)
          (B := S.B n) (hpos := S.hposAt n) (hE := S.hEAt n) (K := Kfun n)
          (hU := hU) (yI := yI) (hyB := hyB) (h := h n) (τ := τ) (ε := ε)
          (s := x)).mp hxLift
        exact h.1
      have hxGlob : rt.IsGlobalEmbedding (S.B n) x.1 :=
        (rt.mem_embeddingEvent (S.B n) (Uset := Uset) (yI := yI) (s := x)).mp hxEmb
      change x ∈ rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
        (Kfun n) (h n) τ ε hU uI yI huU hyB
      rw [rt.mem_acceptanceEvent]
      exact ⟨hxPhase, hxGlob, hxComp⟩
    have hprob_good : L / 2 ≤
        (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
          (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
          (Good ∩ rt.embeddingEvent (S.B n) Uset yI) :=
      le_trans hgood hgood_le_prob
    have hmono := FinProb.prob_mono
      (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)) hsub
    have := le_trans hprob_good hmono
    change L / 2 ≤
      (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB)
    exact this
  have hEv : ∀ᶠ n : ℕ in Filter.atTop,
      L / 2 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 n).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    filter_upwards [hColl'] with n hn
    exact hprob_n n hn
  have hA : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε0 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 n).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hEv
    refine ⟨L / 2, by linarith, fun n1 => ⟨max n0 n1, le_max_right _ _, ?_⟩⟩
    exact hn0 (max n0 n1) (le_max_left _ _)
  simpa using exists_subsequence_maximal_unselected_for (S := S)
    (α := fun n : ℕ => rt.ExtSample (S.W n) Uset yI)
    (π := fun n (s : rt.ExtSample (S.W n) Uset yI) => s.1)
    (μ := fun n : ℕ => rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 n)
    (A := fun n : ℕ => rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) τ ε hU uI yI huU hyB)
    hA

end LeafRootedTree

end LeafCondition
