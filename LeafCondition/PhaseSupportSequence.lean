import LeafCondition.PhaseSupportMaximal
import LeafCondition.PhaseStepData

/-! # Uniform diagonal subsequence for the support-event maximal-set theorem

The maximal-set theorem gives, for each fixed `v ∉ Dstar` and each fixed
`ε' > 0`, an eventual bound.  For the sequence-level phase construction we need
the bound at the `k`-th term with a **fixed** sequence `b k → 0`, uniformly in
`v` and in the predictor `q`.  This file performs the standard diagonal
subsequence extraction.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- Diagonal subsequence for a sequence of predicates each of which holds
eventually. -/
lemma exists_subsequence_of_forall_eventually {P : ℕ → ℕ → Prop}
    (h : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, P n k) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ j, j ≤ f j) ∧ ∀ k, P (f k) k := by
  classical
  have hk : ∀ k : ℕ, ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → P n k := by
    intro k
    exact Filter.eventually_atTop.mp (h k)
  choose n0 hn0 using hk
  let f : ℕ → ℕ := Nat.rec (max (n0 0) 0) (fun k m => max (n0 (k + 1)) (m + 1))
  have hfsucc : ∀ k, f (k + 1) = max (n0 (k + 1)) (f k + 1) := fun _ => rfl
  have hge : ∀ k, n0 k ≤ f k := by
    intro k
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
        rw [hfsucc]
        exact le_max_left _ _
  have hstep : ∀ k, f k + 1 ≤ f (k + 1) := by
    intro k
    rw [hfsucc]
    exact le_max_right _ _
  have hmono : StrictMono f := strictMono_nat_of_lt_succ hstep
  have hle : ∀ k, k ≤ f k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have := hstep k
        omega
  refine ⟨f, hmono, hle, ?_⟩
  intro k
  exact hn0 k (f k) (hge k)

set_option maxHeartbeats 3000000 in
/-- The support-event maximal-set theorem with a uniform diagonal unselected
bound `b k`. -/
theorem exists_subsequence_maximal_unselected_support_uniform {k : ℕ} {κ lam : ℝ}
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
    (b : ℕ → ℝ) (hb : ∀ k : ℕ, 0 < b k) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧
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
        ∀ k : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
          ∀ q : (↥rt.R → S.W (f k)) → S.W (f k),
            (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
              r1 r2 (f k)).prob
              (rt.acceptanceEvent (S.B (f k)) (S.hposAt (f k)) (S.hEAt (f k))
                D hDI (Kfun (f k)) (h (f k)) τ ε hU uI yI huU hyB ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f k)) Uset yI =>
                  s.1 ∈ xAssignEvent rt Dstar hDstar (gstar k)) ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f k)) Uset yI =>
                  s.1 ∈ xvEvent rt v q)) ≤ b k := by
  classical
  obtain ⟨f0, hf0mono, hf0le, Dstar, hDstar, gstar, c1, hc1, hpos, hunsel⟩ :=
    rt.exists_subsequence_maximal_unselected_support_auto S hlam hκ D hDI Kfun h
      δ τ c0 hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02
  let P : ℕ → ℕ → Prop := fun n k =>
    ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)).prob
          (rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b k
  have hP : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, P n k := by
    intro k
    let Vs : Finset ↥rt.I := Finset.univ.filter (fun v : ↥rt.I => v.1 ∉ Dstar)
    have hV : ∀ v ∈ Vs, ∀ᶠ n in Filter.atTop,
        ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f0 n)).prob
            (rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                s.1 ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                s.1 ∈ xvEvent rt v q)) ≤ b k := by
      intro v hv
      have hvnot : v.1 ∉ Dstar := (Finset.mem_filter.mp hv).2
      obtain ⟨n0, hn0⟩ := hunsel v hvnot (b k) (hb k)
      exact Filter.eventually_atTop.mpr ⟨n0, fun n hn q => hn0 n hn q⟩
    have hall := eventually_forall_of_eventually Vs
      (fun v n => ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)).prob
          (rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b k) hV
    filter_upwards [hall] with n hn
    intro v hv
    exact hn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  obtain ⟨g, hgmono, hgle, hgP⟩ := exists_subsequence_of_forall_eventually hP
  refine ⟨fun j => f0 (g j), hf0mono.comp hgmono, fun j => ?_,
    Dstar, hDstar, fun j => gstar (g j), c1, hc1, ?_, ?_⟩
  · exact le_trans (hgle j) (hf0le (g j))
  · intro j
    exact hpos (g j)
  · intro k v hv q
    exact hgP k v hv q

/-- Parameter choice for the smallness condition of the phase step.

If every component of `Dstar` has at most `N` vertices, the component set has
cardinality `C`, and `b k > 0`, then choosing
`a = c1 / (8(C+1))` and `δ' k = 8 b k (N+1)(C+1) / c1` makes the phase-step
smallness condition hold for every `k`. -/
lemma exists_small_phase_parameters
    (Dstar : Finset V) (c1 : ℝ) (hc1 : 0 < c1)
    (N : ℕ) (hN : ∀ J ∈ rt.components Dstar,
      (Fintype.card ↥J : ℝ) ≤ (N : ℝ))
    (b : ℕ → ℝ) (hb : ∀ k : ℕ, 0 < b k)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0)) :
    ∃ (a : ℝ) (δ' : ℕ → ℝ),
      (0 < a) ∧ (∀ k : ℕ, 0 < δ' k) ∧
      Filter.Tendsto δ' Filter.atTop (𝓝 0) ∧
      ∀ k : ℕ, (∑ J ∈ rt.components Dstar,
        ((Fintype.card ↥J : ℝ) * b k / δ' k + a)) ≤ c1 / 2 := by
  classical
  let C : ℕ := (rt.components Dstar).card
  let a : ℝ := c1 / (8 * ((C : ℝ) + 1))
  let δ' : ℕ → ℝ := fun k => 8 * b k * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ha0 : 0 < a := by
    exact div_pos hc1 (by positivity)
  have hδ'0 : ∀ k : ℕ, 0 < δ' k := by
    intro k
    have hb0 := hb k
    exact div_pos (by positivity) hc1
  have hδ't : Filter.Tendsto δ' Filter.atTop (𝓝 0) := by
    have hconst : Filter.Tendsto
        (fun _ : ℕ => 8 * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1)
        Filter.atTop (𝓝 (8 * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1)) :=
      tendsto_const_nhds
    have hmul : Filter.Tendsto
        (fun k : ℕ => (8 * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1) * b k)
        Filter.atTop (𝓝 0) := by
      simpa using hconst.mul hb0
    have hfun : δ' = fun k : ℕ =>
        (8 * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1) * b k := by
      funext k
      simp only [δ']
      ring
    rw [hfun]
    exact hmul
  refine ⟨a, δ', ha0, hδ'0, hδ't, ?_⟩
  intro k
  have hb0 := hb k
  have hterm : ∀ J ∈ rt.components Dstar,
      (Fintype.card ↥J : ℝ) * b k / δ' k ≤ c1 / (8 * ((C : ℝ) + 1)) := by
    intro J hJ
    have hle := hN J hJ
    have hδ'eq : δ' k = 8 * b k * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1 := rfl
    rw [hδ'eq]
    have h1 : (Fintype.card ↥J : ℝ) * b k /
        (8 * b k * ((N : ℝ) + 1) * ((C : ℝ) + 1) / c1) =
        (Fintype.card ↥J : ℝ) * c1 /
          (8 * ((N : ℝ) + 1) * ((C : ℝ) + 1)) := by
      field_simp [hb0.ne', hc1.ne', hN1.ne', hC1.ne']
    rw [h1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hle
      (by positivity : (0 : ℝ) ≤ c1 * (8 * ((C : ℝ) + 1)))
    nlinarith [hmul, hc1.le, hN1.le, hC1.le]
  calc
    (∑ J ∈ rt.components Dstar,
        ((Fintype.card ↥J : ℝ) * b k / δ' k + a))
        ≤ ∑ J ∈ rt.components Dstar,
            (c1 / (8 * ((C : ℝ) + 1)) + c1 / (8 * ((C : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro J hJ
          exact add_le_add (hterm J hJ) le_rfl
    _ = (C : ℝ) * (c1 / (8 * ((C : ℝ) + 1)) +
          c1 / (8 * ((C : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (C : ℝ) * (c1 / (4 * ((C : ℝ) + 1))) := by
          field_simp [hC1.ne']
          ring
    _ ≤ c1 / 2 := by
          field_simp [hC1.ne']
          nlinarith [hc1.le, hC0]

end LeafRootedTree

end LeafCondition
