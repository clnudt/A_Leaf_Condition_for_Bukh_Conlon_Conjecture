import LeafCondition.PhaseSupportMaximal
import LeafCondition.PhaseMaximalSetIn
import LeafCondition.PhaseSupportStep
import LeafCondition.PhaseSupportSequence

/-! # Maximal admissible sets inside the pending set, for the support event

This is the `Dstar ⊆ D` version of the support-event maximal-set theorem,
needed by the phase step.  It combines the collision lower bound of
`PhaseSupportMaximal` with `exists_subsequence_maximal_unselected_for_in`.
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
theorem exists_subsequence_maximal_unselected_support_for_in {k : ℕ} {κ lam : ℝ}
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
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f j)).prob
            (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstar.trans hDI) (gstar j))) ∧
        ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
                r1 r2 (f j)).prob
                (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
                  D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
                  (Dstar := Dstar) (hDstar.trans hDI) (gstar j) ∩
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
  obtain ⟨f, hf, hle, Dstar, hDstarD, gstar, c1, hc1, hpos, hunsel⟩ :=
    exists_subsequence_maximal_unselected_for_in (S := S)
      (α := fun n : ℕ => rt.ExtSample (S.W n) Uset yI)
      (π := fun n (s : rt.ExtSample (S.W n) Uset yI) => s.1)
      (μ := fun n : ℕ => rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 n)
      (A := fun n : ℕ => rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
        (Kfun n) (h n) τ ε hU uI yI huU hyB)
      D hDI hA
  refine ⟨f, hf, hle, Dstar, hDstarD, gstar, c1, hc1, ?_, ?_⟩
  · intro j
    have h := hpos j
    simpa only [supportEvent, phaseExtendedLawAt] using h
  · intro v hvD hvnot ε' hε'
    obtain ⟨j0, hj0⟩ := hunsel v hvD hvnot ε' hε'
    refine ⟨j0, ?_⟩
    intro j hj q
    have h := hj0 j hj q
    simpa only [supportEvent, xvEvent, phaseExtendedLawAt, Finset.mem_filter,
      Finset.mem_univ, true_and, and_assoc] using h

set_option maxHeartbeats 3000000 in
/-- The `Dstar ⊆ D` support-event maximal-set theorem with a uniform diagonal
unselected bound for the pending vertices `v ∈ D \ Dstar`. -/
theorem exists_subsequence_maximal_unselected_support_uniform_for_in
    {k : ℕ} {κ lam : ℝ}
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
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε)
    (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 < b k)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f j)).prob
            (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstar.trans hDI) (gstar j))) ∧
        ∀ k : ℕ, ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar →
          ∀ q : (↥rt.R → S.W (f k)) → S.W (f k),
            (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
              r1 r2 (f k)).prob
              (rt.supportEvent (S.B (f k)) (S.hposAt (f k)) (S.hEAt (f k))
                D hDI (Kfun (f k)) (h (f k)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstar.trans hDI) (gstar k) ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f k)) Uset yI =>
                  s.1 ∈ xvEvent rt v q)) ≤ b k := by
  classical
  obtain ⟨f0, hf0mono, hf0le, Dstar, hDstar, gstar, c1, hc1, hpos, hunsel⟩ :=
    rt.exists_subsequence_maximal_unselected_support_for_in S hlam hκ D hDI Kfun h
      δ τ c0 hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02
  let P : ℕ → ℕ → Prop := fun n k =>
    ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)).prob
          (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstar.trans hDI) (gstar n) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b k
  have hP : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, P n k := by
    intro k
    let Vs : Finset ↥rt.I :=
      Finset.univ.filter (fun v : ↥rt.I => v.1 ∈ D ∧ v.1 ∉ Dstar)
    have hV : ∀ v ∈ Vs, ∀ᶠ n in Filter.atTop,
        ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f0 n)).prob
            (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstar.trans hDI) (gstar n) ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                s.1 ∈ xvEvent rt v q)) ≤ b k := by
      intro v hv
      have hvD : v.1 ∈ D := (Finset.mem_filter.mp hv).2.1
      have hvnot : v.1 ∉ Dstar := (Finset.mem_filter.mp hv).2.2
      obtain ⟨n0, hn0⟩ := hunsel v hvD hvnot (b k) (hbpos k)
      exact Filter.eventually_atTop.mpr ⟨n0, fun n hn q => hn0 n hn q⟩
    have hall := eventually_forall_of_eventually Vs
      (fun v n => ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)).prob
          (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstar.trans hDI) (gstar n) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b k) hV
    filter_upwards [hall] with n hn
    intro v hvD hvnot
    exact hn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD, hvnot⟩)
  obtain ⟨g, hgmono, hgle, hgP⟩ := exists_subsequence_of_forall_eventually hP
  refine ⟨fun j => f0 (g j), hf0mono.comp hgmono, fun j => ?_,
    Dstar, hDstar, fun j => gstar (g j), c1, hc1, ?_, ?_⟩
  · exact le_trans (hgle j) (hf0le (g j))
  · intro j
    exact hpos (g j)
  · intro k v hvD hvnot q
    exact hgP k v hvD hvnot q

end LeafRootedTree

end LeafCondition
