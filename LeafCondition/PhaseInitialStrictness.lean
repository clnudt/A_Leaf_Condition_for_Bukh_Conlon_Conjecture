import LeafCondition.PhaseInitialLaw
import LeafCondition.Counterexample
import LeafCondition.MaximalSet
import LeafCondition.ConnectedI
import LeafCondition.Balance
import LeafCondition.SequenceMaximalSet

/-! # Strictness of the maximal set at the initial phase

At the initial phase \(D=I\), the maximal-set theorem can only return
`Dstar ⊆ I`.  If `Dstar = I`, then the event `{X_I = g(W)}` is contained in
`initialPredictionEvent g`, whose probability is bounded by the tree
prediction estimate
\[
  \frac{2\kappa^{|V|}}{n^m p^{e_T}},
\]
which tends to zero along a counterexample sequence.  This contradicts the
maximal-set positive lower bound, so `Dstar ≠ I`.

The smallness of the prediction estimate is isolated as `hPredSmall`; it is
later derived from the admissibility bound `e_T ≤ λ m` and `n p^λ → ∞`.
-/

namespace LeafCondition

namespace LeafRootedTree

open Filter
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (rt : LeafRootedTree V)

lemma two_le_card_V (rt : LeafRootedTree V) : 2 ≤ Fintype.card V := by
  have hR : 0 < rt.R.card := Finset.card_pos.mpr rt.R_nonempty
  have hI : 0 < rt.I.card := Finset.card_pos.mpr rt.I_nonempty
  have h := Finset.card_union_of_disjoint rt.R_disjoint_I
  rw [rt.univ_eq_union, Finset.card_univ] at h
  omega

lemma eT_le_mul_m_of_admissible {lam : ℝ} (hadm : rt.IsAdmissible lam) :
    (rt.eT : ℝ) ≤ lam * (rt.m : ℝ) := by
  have hconn : (rt.G.induce (↑rt.I : Set V)).Connected := rt.isTree_induce_I.connected
  have h := hadm.2.2 rt.I (Finset.Subset.refl rt.I) rt.I_nonempty hconn
  rw [rt.eS_I] at h
  simpa [LeafRootedTree.m] using h

set_option maxHeartbeats 2000000 in
lemma initial_prediction_bound_tendsto
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hadm : rt.IsAdmissible lam) :
    ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        (((S.B n).n : ℝ) ^ (rt.m : ℝ) *
          ((S.B n).p : ℝ) ^ (rt.eT : ℝ)) ≤ ε' := by
  intro ε' hε'
  let A : ℝ := 2 * (κ : ℝ) ^ (Fintype.card V : ℝ)
  have hκpos : 0 < κ := by linarith
  have hApos : 0 < A := by
    dsimp only [A]
    exact mul_pos zero_lt_two (Real.rpow_pos_of_pos hκpos _)
  have heT := rt.eT_le_mul_m_of_admissible hadm
  have hmone : (1 : ℝ) ≤ (rt.m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt rt.m_pos
  have hbound : ∀ n : ℕ,
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
          (((S.B n).n : ℝ) ^ (rt.m : ℝ) * ((S.B n).p : ℝ) ^ (rt.eT : ℝ)) ≤
        A / ((n : ℝ) + 1) := by
    intro n
    let B := S.B n
    have hNr : B.IsNearRegular κ := S.nearRegular n
    have hn : 0 < B.n := S.hnAt n
    have hE : 0 < ecard B.G := S.hEAt n
    have hp_pos : 0 < B.p := B.p_pos hNr hn hE
    have hp_le_one : B.p ≤ 1 := B.p_le_one hn
    have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
    have hnm : (0 : ℝ) < (B.n : ℝ) ^ (rt.m : ℝ) :=
      Real.rpow_pos_of_pos hnR _
    have hpe : B.p ^ (lam * (rt.m : ℝ)) ≤ B.p ^ (rt.eT : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one (by linarith [heT])
    have hpow_le : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (rt.m : ℝ) := by
      have hbase : (1 : ℝ) ≤ ((n : ℝ) + 1) := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have h := Real.rpow_le_rpow_of_exponent_le hbase hmone
      simpa using h
    have hbase_le : ((n : ℝ) + 1) ^ (rt.m : ℝ) ≤
        (B.n * B.p ^ lam) ^ (rt.m : ℝ) := by
      exact Real.rpow_le_rpow (by positivity) (S.p_lam n) (by positivity)
    have hmul : (B.n * B.p ^ lam) ^ (rt.m : ℝ) =
        (B.n : ℝ) ^ (rt.m : ℝ) * (B.p ^ lam) ^ (rt.m : ℝ) := by
      rw [Real.mul_rpow (le_of_lt hnR)
        (le_of_lt (Real.rpow_pos_of_pos hp_pos lam))]
    have hpow_mul : (B.p ^ lam) ^ (rt.m : ℝ) =
        B.p ^ (lam * (rt.m : ℝ)) :=
      (Real.rpow_mul (le_of_lt hp_pos) lam (rt.m : ℝ)).symm
    have hden_ge : ((n : ℝ) + 1) ^ (rt.m : ℝ) ≤
        (B.n : ℝ) ^ (rt.m : ℝ) * B.p ^ (rt.eT : ℝ) := by
      calc
        ((n : ℝ) + 1) ^ (rt.m : ℝ) ≤
            (B.n * B.p ^ lam) ^ (rt.m : ℝ) := hbase_le
        _ = (B.n : ℝ) ^ (rt.m : ℝ) * (B.p ^ lam) ^ (rt.m : ℝ) := hmul
        _ = (B.n : ℝ) ^ (rt.m : ℝ) * B.p ^ (lam * (rt.m : ℝ)) := by
          rw [hpow_mul]
        _ ≤ (B.n : ℝ) ^ (rt.m : ℝ) * B.p ^ (rt.eT : ℝ) :=
          mul_le_mul_of_nonneg_left hpe (le_of_lt hnm)
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (rt.m : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h1 : A / ((B.n : ℝ) ^ (rt.m : ℝ) * B.p ^ (rt.eT : ℝ)) ≤
        A / ((n : ℝ) + 1) ^ (rt.m : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hApos) hpow_pos hden_ge
    have h2 : A / ((n : ℝ) + 1) ^ (rt.m : ℝ) ≤ A / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (le_of_lt hApos) (by positivity) hpow_le
    exact h1.trans h2
  have hlim : Filter.Tendsto (fun n : ℕ => A / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hev : ∀ᶠ n : ℕ in Filter.atTop, A / ((n : ℝ) + 1) < ε' :=
    (tendsto_order.1 hlim).2 ε' hε'
  filter_upwards [hev] with n hn
  exact (hbound n).trans (le_of_lt hn)

set_option maxHeartbeats 2000000 in
theorem initial_Dstar_ne
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hκ : 1 ≤ κ) (hcard : 2 ≤ Fintype.card V)
    (f : ℕ → ℕ) (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
    (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤ (S.initialPhaseLawAt (f j)).prob
      (S.acceptanceEventAt (f j) ∩
        LeafCondition.xAssignEvent rt Dstar hDstar (gstar j)))
    (hPredSmall : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ j : ℕ in Filter.atTop,
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        (((S.B (f j)).n : ℝ) ^ (rt.m : ℝ) *
          ((S.B (f j)).p : ℝ) ^ (rt.eT : ℝ)) ≤ ε') :
    Dstar ≠ rt.I := by
  intro hEq
  subst Dstar
  have hevent : ∀ j : ℕ, (S.initialPhaseLawAt (f j)).prob
      (S.acceptanceEventAt (f j) ∩
        LeafCondition.xAssignEvent rt rt.I hDstar (gstar j)) ≤
      (S.initialPhaseLawAt (f j)).prob (rt.initialPredictionEvent (gstar j)) := by
    intro j
    apply FinProb.prob_mono
    intro ω hω
    have hω' : ω ∈ LeafCondition.xAssignEvent rt rt.I hDstar (gstar j) :=
      (Finset.mem_inter.mp hω).2
    simp only [LeafCondition.xAssignEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω'
    rw [rt.mem_initialPredictionEvent]
    funext v
    have h := congrFun hω' v
    simpa using h
  have hpred : ∀ j : ℕ,
      (S.initialPhaseLawAt (f j)).prob (rt.initialPredictionEvent (gstar j)) ≤
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        (((S.B (f j)).n : ℝ) ^ (rt.m : ℝ) *
          ((S.B (f j)).p : ℝ) ^ (rt.eT : ℝ)) := by
    intro j
    exact rt.innerPhaseLaw_predictionEvent_le (S.B (f j)) (S.hposAt (f j))
      (S.hEAt (f j)) (rt.initialKernel (S.B (f j)) (S.hnAt (f j)))
      (S.nearRegular (f j)) (S.hnAt (f j)) hκ hcard (gstar j)
  have hsmall := hPredSmall (c1 / 2) (by linarith)
  obtain ⟨j, hj⟩ := hsmall.exists
  have h1 := hpos j
  have h2 := hevent j
  have h3 := hpred j
  linarith

set_option maxHeartbeats 4000000 in
theorem exists_initial_maximal_strict
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hadm : rt.IsAdmissible lam) :
    ∃ (f : ℕ → ℕ) (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
      (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
      (c1 : ℝ),
      StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧ 0 < c1 ∧
      (∀ j : ℕ, c1 ≤ (S.initialPhaseLawAt (f j)).prob
        (S.acceptanceEventAt (f j) ∩
          LeafCondition.xAssignEvent rt Dstar hDstar (gstar j))) ∧
      Dstar ≠ rt.I ∧
      (∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' → ∃ j0 : ℕ,
        ∀ j : ℕ, j0 ≤ j → ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
          (S.initialPhaseLawAt (f j)).prob
            (S.acceptanceEventAt (f j) ∩
              LeafCondition.xAssignEvent rt Dstar hDstar (gstar j) ∩
                LeafCondition.xvEvent rt v q) ≤ ε') := by
  obtain ⟨f, hf, hle, Dstar, hDstar, gstar, c1, hc1, hpos, hunsel⟩ :=
    LeafCondition.exists_subsequence_maximal_unselected_of_sequence S hlam hκ
  have hPredSmall : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ j : ℕ in Filter.atTop,
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        (((S.B (f j)).n : ℝ) ^ (rt.m : ℝ) *
          ((S.B (f j)).p : ℝ) ^ (rt.eT : ℝ)) ≤ ε' := by
    intro ε' hε'
    have h := rt.initial_prediction_bound_tendsto S hlam hκ hadm ε' hε'
    rw [Filter.eventually_atTop] at h ⊢
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun j hj => hN (f j) (le_trans hj (hle j))⟩
  have hDneI := rt.initial_Dstar_ne S hκ rt.two_le_card_V f Dstar hDstar
    gstar c1 hc1 hpos hPredSmall
  exact ⟨f, Dstar, hDstar, gstar, c1, hf, hle, hc1, hpos, hDneI, hunsel⟩

end LeafRootedTree

end LeafCondition
