import LeafCondition.PhaseStepMaximal
import LeafCondition.PhaseInjectivity
import LeafCondition.PhaseStepLimits

/-! # Positive mass of the global-embedding event for the extended phase law

This file combines the extended accepted-mass lower bound
(`liftedAcceptedMass_acceptedEmbedding_ge_of_collisionBound_sum_le_one`) with
the probability comparison `liftedAcceptedMass_le_prob` to show that the
global-embedding event under the extended phase law has a positive probability,
conditional on the collision bracket being smaller than half the acceptance
lower bound.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The collision bracket in
`liftedAcceptedMass_acceptedEmbedding_ge_of_collisionBound_sum_le_one` at host
`n`. -/
noncomputable def phaseCollisionBracketAt {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (δ : ℕ → ℝ) (τ : ℝ) (n : ℕ) : ℝ :=
  let C_old : ℝ :=
    ((Fintype.card (rt.PairIndex D) : ℝ) +
        (Fintype.card (rt.OldLIndex D) : ℝ)) * (δ n / τ) +
      ((Fintype.card (rt.NewRootLIndex D) : ℝ) +
          ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
          (Fintype.card (rt.NewRootPairIndex D) : ℝ)) *
        (κ / (S.B n).avgDegree)
  let C_sel : ℝ := (2 * (Fintype.card V : ℝ) + 1) * (δ n / τ)
  C_old + C_sel

set_option maxHeartbeats 1000000 in
/-- The global-embedding event has probability at least `L / 2` under the
extended phase law, provided the collision bracket is smaller than `L / 2`,
where `L = ε * ((c0 - 2ε) * τ ^ s)`. -/
lemma extendedLaw_embedding_ge_of_collision {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε)
    (hColl : rt.phaseCollisionBracketAt S D δ τ n <
      ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) / 2) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) / 2 ≤
      (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 n).prob (rt.phaseEmbeddingEvent S Uset yI n) := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L : ℝ := ε * ((c0 - 2 * ε) * τ ^ s)
  have hLpos : 0 < L := by
    have hτpos : 0 < τ := (hphase 0).1
    have hpow : 0 < τ ^ s := pow_pos hτpos s
    positivity
  have hnpos : 0 < (S.B n).n := S.hnAt n
  have hcardpos : 0 < Fintype.card (S.W n) := by
    have hncard : (S.B n).n = Fintype.card (S.W n) := (S.B n).n_eq_card
    rw [hncard] at hnpos
    exact hnpos
  have hne : Nonempty (S.W n) := Fintype.card_pos_iff.mp hcardpos
  let rdata0 : rt.ResampleData (S.W n) Uset yI :=
    (none, Classical.choice hne, Classical.choice hne)
  let Lset : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → S.W n) :=
    (rt.phaseEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) τ ∩
      rt.goodEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU yI hyB
        (h n) τ ε).image (rt.phaseCoords D hDI)
  let A : Finset (rt.ExtSample (S.W n) Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) hU yI hyB (h n) τ ε ∩
      rt.comparisonEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU
        uI yI huU hyB ε
  have hmain := rt.liftedAcceptedMass_acceptedEmbedding_ge_of_collisionBound_sum_le_one
    (D := D) (hDI := hDI) (Uset := Uset)
    (B := S.B n) (hpos := S.hposAt n) (hE := S.hEAt n)
    (K := Kfun n) (h := h n) (δ := δ n) (τ := τ) (c0 := c0)
    (hphase := hphase n) (hU := hU) (uI := uI) (yI := yI)
    (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
    (h12 := h12) (hn := S.hnAt n) (huy := huy) (hr1 := hr1) (hr2 := hr2)
    (hNr := S.nearRegular n) (rdata0 := rdata0) (ε := ε) (hε := hε)
  have hmain' : ε * ((c0 - 2 * ε) * τ ^ s) -
      rt.phaseCollisionBracketAt S D δ τ n ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n) (S.hEAt n)
        (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
        Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) := by
    change ε * ((c0 - 2 * ε) * τ ^ s) -
      ((↑(Fintype.card (rt.PairIndex D)) + ↑(Fintype.card (rt.OldLIndex D))) *
          (δ n / τ) +
        (↑(Fintype.card (rt.NewRootLIndex D)) +
            ↑((rt.Rset D).card) * ↑((rt.I \ D).card) +
            ↑(Fintype.card (rt.NewRootPairIndex D))) *
          (κ / (S.B n).avgDegree) +
        (2 * ↑(Fintype.card V) + 1) * (δ n / τ)) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n) (S.hEAt n)
        (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
        Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI)
    exact hmain
  have hlow : L / 2 ≤ rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
      (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
      huU hyB r1 r2 (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) := by
    dsimp only [L]
    linarith
  have hle1 : rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
      (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
      (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) ≤
      (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (A ∩ rt.embeddingEvent (S.B n) Uset yI) :=
    rt.liftedAcceptedMass_le_prob (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
      (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
      (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI)
  have hle2 : (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
      (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (A ∩ rt.embeddingEvent (S.B n) Uset yI) ≤
      (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (rt.embeddingEvent (S.B n) Uset yI) :=
    FinProb.prob_mono _ (Finset.inter_subset_right)
  have hemb : rt.embeddingEvent (S.B n) Uset yI =
      rt.phaseEmbeddingEvent S Uset yI n := by
    apply Finset.ext
    intro x
    rw [rt.mem_embeddingEvent]
    change rt.IsGlobalEmbedding (S.B n) x.1 ↔
      x ∈ Finset.univ.filter (fun s : rt.ExtSample (S.W n) Uset yI =>
        rt.IsGlobalEmbedding (S.B n) s.1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) / 2
        = L / 2 := by rfl
    _ ≤ rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
        (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) := hlow
    _ ≤ (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (A ∩ rt.embeddingEvent (S.B n) Uset yI) := hle1
    _ ≤ (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (rt.embeddingEvent (S.B n) Uset yI) := hle2
    _ = (rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)).prob
        (rt.phaseEmbeddingEvent S Uset yI n) := by rw [hemb]
    _ = (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 n).prob (rt.phaseEmbeddingEvent S Uset yI n) := rfl

set_option maxHeartbeats 2000000 in
/-- Along a counterexample sequence, if `δ n → 0`, then the global-embedding
event under the extended phase law has a uniform positive probability lower
bound infinitely often. -/
theorem eventually_extendedLaw_embedding_ge {k : ℕ} {κ lam : ℝ}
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
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε0 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 n).prob (rt.phaseEmbeddingEvent S Uset yI n) := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L : ℝ := ε * ((c0 - 2 * ε) * τ ^ s)
  have hτ : 0 < τ := (hphase 0).1
  have hLpos : 0 < L := by
    have hpow : 0 < τ ^ s := pow_pos hτ s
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
    hτ hκ hδ (fun n => S.avgDegree_ge hlam n)
    (A := A) (B := B) (C := C) hA0 hB0 hC0
    (L := L / 2) (by linarith)
  have hColl' : ∀ᶠ n : ℕ in Filter.atTop,
      rt.phaseCollisionBracketAt S D δ τ n < L / 2 := by
    filter_upwards [hColl] with n hn
    exact hn
  have hEv : ∀ᶠ n : ℕ in Filter.atTop,
      L / 2 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 n).prob (rt.phaseEmbeddingEvent S Uset yI n) := by
    filter_upwards [hColl'] with n hn
    exact rt.extendedLaw_embedding_ge_of_collision S D hDI Kfun h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 n ε hε hc02 hn
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨L / 2, by linarith, fun n0' => ⟨max n0 n0', le_max_right _ _, ?_⟩⟩
  exact hn0 (max n0 n0') (le_max_left _ _)

set_option maxHeartbeats 2000000 in
/-- The maximal-set argument for the extended phase law with the uniform positive
lower bound discharged by `eventually_extendedLaw_embedding_ge`. -/
theorem exists_subsequence_maximal_unselected_extended_auto {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ)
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
        (∀ j : ℕ, c1 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 (f j)).prob
          (rt.phaseEmbeddingEvent S Uset yI (f j) ∩ Finset.univ.filter
            (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 (f j)).prob
                (rt.phaseEmbeddingEvent S Uset yI (f j) ∩ Finset.univ.filter
                  (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)) ∩
                  Finset.univ.filter
                    (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                      s.1 ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  have hκpos : 0 < κ := by linarith
  have hA := rt.eventually_extendedLaw_embedding_ge S hlam hκpos D hDI Kfun h δ τ c0
    hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02
  exact rt.exists_subsequence_maximal_unselected_extended S D hDI Kfun h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hA

end LeafRootedTree

end LeafCondition
