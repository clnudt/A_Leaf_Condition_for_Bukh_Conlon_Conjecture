import LeafCondition.PhaseExtendedOldMarginal
import LeafCondition.PhaseAcceptedStepFinal

/-! # The accepted old-component bound from the phase-event atom bound

The phase-event atom bound proven in `PhaseExtendedOldMarginal` gives
`acceptedAtomMass (acceptanceEvent) ≤ δ n / τ`.  Since `δ n → 0`, this yields
the eventual `ε'` bound `hOld` required by the accepted successor phase step.
-/

namespace LeafCondition

namespace LeafRootedTree

open Filter
open scoped Topology

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (rt : LeafRootedTree V)

set_option maxHeartbeats 2000000 in
lemma hOld_of_tendsto
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hτ : 0 < τ) (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (ε : ℝ) :
    ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ v : ↥rt.I, v.1 ∉ D → ∀ q : (↥rt.R → S.W n) → S.W n,
        rt.acceptedAtomMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI
            (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
            (S.hnAt n)
            (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
              (Kfun n) (h n) τ ε hU uI yI huU hyB) v q ≤ ε' := by
  intro ε' hε'
  have hδτ : Filter.Tendsto (fun n : ℕ => δ n / τ) Filter.atTop (𝓝 0) := by
    have := hδ.mul_const (τ⁻¹)
    simpa [div_eq_mul_inv] using this
  have hev : ∀ᶠ n : ℕ in Filter.atTop, δ n / τ < ε' :=
    (tendsto_order.1 hδτ).2 ε' hε'
  filter_upwards [hev] with n hn v hvD q
  exact (rt.acceptedAtomMass_acceptanceEvent_le (B := S.B n)
      (hpos := S.hposAt n) (hE := S.hEAt n) (D := D) (hDI := hDI)
      (K := Kfun n) (h := h n) (δ := δ n) (τ := τ) (c0 := c0)
      (hphase := hphase n) (hU := hU) (uI := uI) (yI := yI) (huU := huU)
      (hyB := hyB) (r1 := r1) (r2 := r2) (hn := S.hnAt n) (ε := ε)
      (v := v) (hvD := hvD) (q := q)).trans (le_of_lt hn)

set_option maxHeartbeats 4000000 in
theorem exists_successor_phase_of_old_bound_accepted_of_tendsto
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 0 < κ) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hτ : 0 < τ) (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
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
      ∃ (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
            r1 r2 (S.hnAt (f j))).expect
            (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j))
              (h (f j)) yI
              (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
                (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)))) ∧
        ((yI.1 ∉ Dstar →
            rt.AcceptedSelectedSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 ε f Dstar hDstarD gstar c1) ∧
          (yI.1 ∈ Dstar →
            rt.AcceptedNoPairSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 ε f Dstar hDstarD gstar c1)) := by
  refine rt.exists_successor_phase_of_old_bound_accepted (S := S) (hlam := hlam)
    (hκ := hκ) (hadm := hadm) (D := D) (hDI := hDI) (Kfun := Kfun)
    (h := h) (δ := δ) (τ := τ) (c0 := c0) (hphase := hphase) (hδ := hδ)
    (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB)
    (r1 := r1) (r2 := r2) (h12 := h12) (huy := huy) (hr1 := hr1)
    (hr2 := hr2) (ε := ε) (hε := hε) (hc02 := hc02)
    (hOld := rt.hOld_of_tendsto (S := S) (D := D) (hDI := hDI)
      (Kfun := Kfun) (h := h) (δ := δ) (τ := τ) (c0 := c0)
      (hphase := hphase) (hτ := hτ) (hδ := hδ) (hU := hU) (uI := uI)
      (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2) (ε := ε))
    (b := b) (hbpos := hbpos) (hb0 := hb0)

lemma tendsto_initialDelta
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam) :
    Filter.Tendsto (fun n : ℕ => 1 / ((S.B n).n : ℝ)) Filter.atTop (𝓝 0) := by
  have h0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h1 ?_ ?_
  · intro n
    positivity
  · intro n
    have hge : ((n : ℝ) + 1) ≤ ((S.B n).n : ℝ) := by exact_mod_cast S.n_ge n
    have hnpos : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
    exact one_div_le_one_div_of_le hnpos hge

lemma eventually_initialPhase
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hm : 1 ≤ rt.m) :
    ∀ᶠ n : ℕ in Filter.atTop,
      rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) rt.I
        (Finset.Subset.refl rt.I) (rt.initialKernel (S.B n) (S.hnAt n))
        rt.initialH (1 / ((S.B n).n : ℝ)) 1 (1 / 2) := by
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (4 * (κ : ℝ) * (rt.m : ℝ) ^ 2), ?_⟩
  intro n hn
  have hn' : 4 * (κ : ℝ) * (rt.m : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by
    have hceil : (Nat.ceil (4 * (κ : ℝ) * (rt.m : ℝ) ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hle : 4 * (κ : ℝ) * (rt.m : ℝ) ^ 2 ≤
        (Nat.ceil (4 * (κ : ℝ) * (rt.m : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
    linarith
  have hκpos : 0 < κ := by linarith
  have hκR : 0 ≤ (κ : ℝ) := le_of_lt hκpos
  have hmR : 0 ≤ (rt.m : ℝ) := Nat.cast_nonneg _
  have hconst : 0 ≤ 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 := by positivity
  have hdeg := S.avgDegree_ge hlam n
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbound : 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / (S.B n).avgDegree ≤ 1 / 2 := by
    have h1 : 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / (S.B n).avgDegree ≤
        2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left hconst hnpos hdeg
    have h2 : 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / ((n : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hnpos]
      nlinarith
    exact h1.trans h2
  exact rt.initialPhase (S.B n) (S.hposAt n) (S.hEAt n) (S.nearRegular n)
    (S.hnAt n) hκ hm hbound

end LeafRootedTree

end LeafCondition
