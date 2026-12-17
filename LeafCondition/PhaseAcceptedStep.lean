import LeafCondition.PhaseAcceptedLaw
import LeafCondition.PhaseStepAcceptance

/-! # Positive acceptance mass under the collision bound

These lemmas combine the collision-bracket bound with the accepted-mass
lower bound for the good phase event, and transfer it to the acceptance event
under the normalized acceptance law.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
/-- The accepted mass of the good phase event is at least `L / 2` when the
collision bracket is below `L / 2`. -/
lemma liftedAcceptedMass_goodEvent_ge_of_collision {k : ℕ} {κ lam : ℝ}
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
      rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n) (S.hEAt n)
        (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
        ((rt.phaseEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) τ ∩
            rt.goodEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU yI hyB
              (h n) τ ε).image (rt.phaseCoords D hDI))
        ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
            (S.hEAt n) (Kfun n) hU yI hyB (h n) τ ε ∩
            rt.comparisonEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU
              uI yI huU hyB ε) ∩ rt.embeddingEvent (S.B n) Uset yI) := by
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
  simpa only [L, s, Lset, A] using hlow

set_option maxHeartbeats 3000000 in
lemma totalAcceptedMass_pos_of_collision {k : ℕ} {κ lam : ℝ}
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
    0 < rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
      (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L : ℝ := ε * ((c0 - 2 * ε) * τ ^ s)
  let Lset : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → S.W n) :=
    (rt.phaseEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) τ ∩
      rt.goodEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU yI hyB
        (h n) τ ε).image (rt.phaseCoords D hDI)
  let A : Finset (rt.ExtSample (S.W n) Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) hU yI hyB (h n) τ ε ∩
      rt.comparisonEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU
        uI yI huU hyB ε
  have hgood : L / 2 ≤ rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
      (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
      huU hyB r1 r2 (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) := by
    simpa only [L, s, Lset, A] using
      rt.liftedAcceptedMass_goodEvent_ge_of_collision S D hDI Kfun h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 n ε hε hc02 hColl
  have hLpos : 0 < L := by
    have hτ : 0 < τ := (hphase 0).1
    positivity
  have hposL : 0 < rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
      (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
      huU hyB r1 r2 (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) :=
    lt_of_lt_of_le (by linarith) hgood
  exact rt.totalAcceptedMass_pos_of_liftedAcceptedMass_pos (S.B n) (S.hposAt n)
    (S.hEAt n) D hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB
    r1 r2 (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) hposL

set_option maxHeartbeats 3000000 in
/-- Under the collision bound, the acceptance event has acceptance-law
probability at least `L / 2`. -/
lemma acceptedLaw_acceptanceEvent_ge_of_collision {k : ℕ} {κ lam : ℝ}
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
    (hZ : 0 < rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n))
    (hColl : rt.phaseCollisionBracketAt S D δ τ n <
      ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) / 2) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) / 2 ≤
      (rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
        (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) hZ).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L : ℝ := ε * ((c0 - 2 * ε) * τ ^ s)
  let Lset : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → S.W n) :=
    (rt.phaseEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) τ ∩
      rt.goodEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU yI hyB
        (h n) τ ε).image (rt.phaseCoords D hDI)
  let A : Finset (rt.ExtSample (S.W n) Uset yI) :=
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) hU yI hyB (h n) τ ε ∩
      rt.comparisonEvent (S.B n) (S.hposAt n) (S.hEAt n) D (Kfun n) hU
        uI yI huU hyB ε
  let accEvent : Finset (rt.ExtSample (S.W n) Uset yI) :=
    rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
      τ ε hU uI yI huU hyB
  let Ltype := ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → S.W n
  have hgood : L / 2 ≤ rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
      (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
      huU hyB r1 r2 (S.hnAt n) Lset (A ∩ rt.embeddingEvent (S.B n) Uset yI) := by
    simpa only [L, s, Lset, A] using
      rt.liftedAcceptedMass_goodEvent_ge_of_collision S D hDI Kfun h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 n ε hε hc02 hColl
  have hsub : (A ∩ rt.embeddingEvent (S.B n) Uset yI) ⊆ accEvent := by
    intro x hx
    rw [Finset.mem_inter] at hx
    obtain ⟨hxA, hxEmb⟩ := hx
    rw [Finset.mem_inter] at hxA
    obtain ⟨hxLift, hxComp⟩ := hxA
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
  have hterm : ∀ l : Ltype,
      rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB
        r1 r2 (S.hnAt n) l
        ((A ∩ rt.embeddingEvent (S.B n) Uset yI) ∩
          rt.liftedFiber D hDI Uset yI l) ≤
      rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n) (S.hposAt n)
        (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB
        r1 r2 (S.hnAt n) l (accEvent ∩ rt.liftedFiber D hDI Uset yI l) := by
    intro l
    exact rt.extendedAcceptedMass_mono_local (S.B n) (S.hposAt n) (S.hEAt n) D
      hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
      (S.hnAt n) l (by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        exact ⟨hsub hx.1, hx.2⟩)
  have hgood_le : rt.liftedAcceptedMass (D := D) (hDI := hDI) (S.B n)
      (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
      huU hyB r1 r2 (S.hnAt n) Lset
      (A ∩ rt.embeddingEvent (S.B n) Uset yI) ≤
      ∑ l : Ltype, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
        uI yI huU hyB r1 r2 (S.hnAt n) l
        (accEvent ∩ rt.liftedFiber D hDI Uset yI l) := by
    change (∑ l ∈ Lset, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
        uI yI huU hyB r1 r2 (S.hnAt n) l
        ((A ∩ rt.embeddingEvent (S.B n) Uset yI) ∩
          rt.liftedFiber D hDI Uset yI l)) ≤
      ∑ l : Ltype, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
        uI yI huU hyB r1 r2 (S.hnAt n) l
        (accEvent ∩ rt.liftedFiber D hDI Uset yI l)
    calc
      (∑ l ∈ Lset, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
          (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
          uI yI huU hyB r1 r2 (S.hnAt n) l
          ((A ∩ rt.embeddingEvent (S.B n) Uset yI) ∩
            rt.liftedFiber D hDI Uset yI l))
          ≤ ∑ l ∈ Lset, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
              (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n)
              hU uI yI huU hyB r1 r2 (S.hnAt n) l
              (accEvent ∩ rt.liftedFiber D hDI Uset yI l) := by
            apply Finset.sum_le_sum
            intro l _
            exact hterm l
      _ ≤ ∑ l : Ltype, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
            (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
            uI yI huU hyB r1 r2 (S.hnAt n) l
            (accEvent ∩ rt.liftedFiber D hDI Uset yI l) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Lset)
            intro l _ _
            exact rt.extendedAcceptedMass_nonneg_local (S.B n) (S.hposAt n)
              (S.hEAt n) D hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI
              huU hyB r1 r2 (S.hnAt n) l
              (accEvent ∩ rt.liftedFiber D hDI Uset yI l)
  have hsum : L / 2 ≤ ∑ l : Ltype, rt.extendedAcceptedMass (D := D) (hDI := hDI)
      (S.B n) (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n)
      hU uI yI huU hyB r1 r2 (S.hnAt n) l
      (accEvent ∩ rt.liftedFiber D hDI Uset yI l) := le_trans hgood hgood_le
  have hLpos : 0 < L := by
    have hτ : 0 < τ := (hphase 0).1
    positivity
  have hZle1 : rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
      (S.hnAt n) ≤ 1 :=
    rt.totalAcceptedMass_le_one (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
  have hprob_eq : (rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
      (S.hnAt n) hZ).prob accEvent =
      (∑ l : Ltype, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
        uI yI huU hyB r1 r2 (S.hnAt n) l
        (accEvent ∩ rt.liftedFiber D hDI Uset yI l)) /
        rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) := by
    simpa only [accEvent] using
      rt.acceptedLaw_prob_extendedAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D
        hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
        (S.hnAt n) hZ accEvent
  rw [hprob_eq]
  have h1 : L / 2 /
      rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
        (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) ≤
      (∑ l : Ltype, rt.extendedAcceptedMass (D := D) (hDI := hDI) (S.B n)
        (S.hposAt n) (S.hEAt n) (Kfun n) (h n) (δ n) τ c0 (hphase n) hU
        uI yI huU hyB r1 r2 (S.hnAt n) l
        (accEvent ∩ rt.liftedFiber D hDI Uset yI l)) /
        rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) :=
    div_le_div_of_nonneg_right hsum (le_of_lt hZ)
  have h2 : L / 2 ≤ L / 2 /
      rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
        (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) := by
    rw [le_div_iff₀ hZ]
    have hnonneg : 0 ≤ L / 2 := le_of_lt (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hZle1 hnonneg
    linarith
  have hLss : L / 2 = ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) / 2 := by
    dsimp only [L, s]
  simpa only [hLss] using le_trans h2 h1

set_option maxHeartbeats 3000000 in
/-- The total accepted mass is positive for every host of an admissible phase
(independently of the collision bracket). -/
lemma totalAcceptedMass_pos_of_phase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε) :
    0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let Ltype := ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U
  let Lset : Finset Ltype :=
    (rt.phaseEvent B hpos hE D hDI K h τ ∩
      rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)
  have hge := rt.acceptedMass_goodEvent_ge B hpos hE D hDI K h δ τ c0 hphase
    hU yI hyB (ε := ε) hε hn
  have hnpos : 0 < Fintype.card U := by
    have hnU : B.n = Fintype.card U := B.n_eq_card
    rw [hnU] at hn
    exact hn
  have hne : Nonempty U := Fintype.card_pos_iff.mp hnpos
  let rdata0 : rt.ResampleData U Uset yI :=
    (none, Classical.choice hne, Classical.choice hne)
  have hsum_eq : (∑ l : Ltype,
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l)) =
      ∑ l : Ltype, rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l) := by
    apply Finset.sum_congr rfl
    intro l _
    exact rt.extendedAcceptedMass_liftedFiber_eq_acceptedMass B hpos hE K h
      δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0 l
  have hnonneg : ∀ l : Ltype, 0 ≤ rt.acceptedMass B hpos hE D hDI K h l
      (rt.phaseFiber D hDI l) := by
    intro l
    change 0 ≤ ∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hphase.2.2.2.1 l ω)
  have hle : (∑ l ∈ Lset, rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l)) ≤
      ∑ l : Ltype, rt.acceptedMass B hpos hE D hDI K h l
        (rt.phaseFiber D hDI l) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Lset)
    intro l _ _
    exact hnonneg l
  have hpos_phase : 0 < (c0 - 2 * ε) * τ ^ s := by
    have hτ : 0 < τ := hphase.1
    exact mul_pos hc02 (pow_pos hτ s)
  have htotal_eq := rt.totalAcceptedMass_eq_sum_extendedAcceptedMass B hpos hE D
    hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
  rw [htotal_eq, hsum_eq]
  exact lt_of_lt_of_le hpos_phase (le_trans hge hle)

end LeafRootedTree

end LeafCondition
