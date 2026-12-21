import LeafCondition.OneBoundaryUpper
import LeafCondition.UnregisteredBound

/-! # Sequence-level one-boundary contradiction

This file connects the one-boundary phase contradiction to a counterexample
sequence with a sequence of phases and a single-boundary component.  It is the
sequence-level form of Lemma 3.2 of the paper.
-/

namespace LeafCondition

open Finset
open Filter
open scoped Topology
open scoped BigOperators

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

lemma eventually_mul_delta_lt {δ : ℕ → ℝ} {C τ : ℝ} (hτ : 0 < τ)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in Filter.atTop, C * δ n < τ := by
  have hconst : Filter.Tendsto (fun _ : ℕ => C) Filter.atTop (𝓝 C) :=
    tendsto_const_nhds
  have hlim : Filter.Tendsto (fun n : ℕ => C * δ n) Filter.atTop (𝓝 (C * 0)) :=
    hconst.mul hδ
  rw [mul_zero] at hlim
  exact hlim.eventually (isOpen_Iio.mem_nhds hτ)

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 1000000 in
/-- Sequence-level one-boundary contradiction: a counterexample sequence with a
phase sequence and a component having a single boundary vertex is impossible. -/
theorem oneBoundary_sequence_phase_contradiction
    {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (hind : ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
      (st : LeafRootedTree V'), st.m < rt.m → st.IsAdmissible lam →
      ∀ (K : ℕ), 0 < K → ∀ (κ' : ℝ), 1 ≤ κ' →
        EmbeddingProposition.{u, v} st K κ' lam)
    (hk : 0 < k)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ) (hτ : 0 < τ) (hc0 : 0 < c0)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (Uset : Finset V) (hU : Uset ∈ rt.components D)
    (hbound : (rt.Bset Uset).card = 1) :
    False := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let dat := rt.oneBoundaryData hbound hadm
  let yI : ↥rt.I := ⟨dat.y, (rt.mem_Bset.mp dat.hyB).1⟩
  have hyB : yI.1 ∈ rt.Bset Uset := dat.hyB
  have hκpos : 0 < κ := by linarith
  obtain ⟨ε, K, γ, hε, hK, hγ, hlt⟩ :=
    exists_oneBoundaryParameters τ c0 κ hτ hc0 hκpos (rt.Rset Uset).card
      (Fintype.card st.Inner) k
  obtain ⟨n0, hn0⟩ := rt.unregistered_edges_eventually_lt S hlam hκ hadm D Uset hU
    hbound hind K hK ε hε γ hγ
  let C : ℝ := (Fintype.card ↥Uset : ℝ) *
    (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ)
  have hMev : ∀ᶠ n : ℕ in Filter.atTop, C * δ n < τ :=
    eventually_mul_delta_lt (C := C) hτ hδ
  rw [Filter.eventually_atTop] at hMev
  obtain ⟨n1, hn1⟩ := hMev
  let n : ℕ := max n0 n1
  have hn0n : n0 ≤ n := le_max_left _ _
  have hn1n : n1 ≤ n := le_max_right _ _
  have hM : (Fintype.card ↥Uset : ℝ) * δ n *
      (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ := by
    have hCn := hn1 n hn1n
    have hCe : C * δ n = (Fintype.card ↥Uset : ℝ) * δ n *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) := by
      dsimp [C]
      ring
    rw [hCe] at hCn
    exact hCn
  have hnreg := hn0 n hn0n
  have hN0 : ∀ G : Finset (st.BlowupVertex K → S.W n),
      st.IsMaximalGood (S.B n) K (rt.oneBoundaryReferenceRoot hbound hadm)
        (rt.oneBoundaryInner hbound hadm) ε G →
      (((st.unregisteredEdges (S.B n) K (rt.oneBoundaryReferenceRoot hbound hadm)
        (rt.oneBoundaryInner hbound hadm) G).card : ℝ) ≤
        γ * ((S.B n).n : ℝ) * (S.B n).avgDegree) := by
    intro G hG
    exact le_of_lt (hnreg G hG)
  have hd : 0 < (S.B n).avgDegree := by
    have hge := S.avgDegree_ge hlam n
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hbounds := (S.B n).nearRegular_degreeBounds (S.nearRegular n) (S.hnAt n)
  have hdeg : ∀ x : S.W n, (S.B n).avgDegree / κ ≤ (deg (S.B n).G x : ℝ) :=
    fun x => (hbounds x).1
  have hnoCopy : ¬ HasClassPreservingCopy rt k (S.B n) := S.noCopy n
  have hnpos : 0 < (S.B n).n := S.hnAt n
  have hcardpos : 0 < Fintype.card (S.W n) := by
    have hncard : (S.B n).n = Fintype.card (S.W n) := (S.B n).n_eq_card
    rw [hncard] at hnpos
    exact hnpos
  have hne : Nonempty (S.W n) := Fintype.card_pos_iff.mp hcardpos
  let z0 : ↥(rt.Bset Uset \ {yI.1}) → S.W n := fun _ => Classical.choice hne
  exact rt.oneBoundary_phase_contradiction_of_maximal hbound hadm (S.B n)
    (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU yI hyB
    ε κ hε hK hκpos hd hdeg hk hnoCopy hM z0 γ hN0 hlt

end LeafRootedTree

end LeafCondition
