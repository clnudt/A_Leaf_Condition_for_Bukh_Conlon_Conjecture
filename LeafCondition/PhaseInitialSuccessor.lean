import LeafCondition.PhaseInitialUpdate
import LeafCondition.ForestCount
import LeafCondition.PhaseRootOldCollisionSharp
import LeafCondition.PhaseStepData
import LeafCondition.PhaseSupportSequence

/-! # Parameter smallness for the initial successor phase

After the initial maximal-set step, the phase event probability estimate needs
\[
  \sum_{J\in\mathrm{components}(D^*)}
    \Bigl(|J|\,\eta_k/\delta'_k+a\Bigr)\le c_1/2.
\]
Taking \(\eta_k=1/(k+1)^2\), \(\delta'_k=1/(k+1)\) and
\(a=c_1/(4m)\), this reduces to \(m/(k+1)\le c_1/4\), which holds for
large \(k\).
-/

namespace LeafCondition

namespace LeafRootedTree

open Filter
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (rt : LeafRootedTree V)

set_option maxHeartbeats 4000000 in
lemma initial_small_sum_bound
    (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I) (c1 : ℝ) (hc1 : 0 < c1) :
    ∃ N0 : ℕ, ∀ k : ℕ, N0 ≤ k →
      ∑ J ∈ rt.components Dstar,
        ((Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) /
            (1 / ((k : ℝ) + 1)) +
          c1 / (4 * (rt.m : ℝ))) ≤ c1 / 2 := by
  classical
  have hmpos : 0 < rt.m := rt.m_pos
  have hmR : (0 : ℝ) < (rt.m : ℝ) := by exact_mod_cast hmpos
  let aVal : ℝ := c1 / (4 * (rt.m : ℝ))
  have haVal : 0 < aVal := by
    dsimp only [aVal]
    exact div_pos hc1 (mul_pos (by norm_num) hmR)
  let N0 : ℕ := Nat.ceil (4 * (rt.m : ℝ) / c1)
  refine ⟨N0, fun k hk => ?_⟩
  have hIcard_nat : (rt.I \ Dstar).card ≤ rt.m := by
    have h := Finset.card_le_card (Finset.sdiff_subset : rt.I \ Dstar ⊆ rt.I)
    simpa [LeafRootedTree.m] using h
  have hcomp_nat : (rt.components Dstar).card ≤ rt.m := by
    have hforest := rt.ecard_induceID_add_components_card Dstar
    have h1 : (rt.components Dstar).card ≤ (rt.I \ Dstar).card := by omega
    exact le_trans h1 hIcard_nat
  have hsumcard : ∑ J ∈ rt.components Dstar, (Fintype.card ↥J : ℝ) =
      ((rt.I \ Dstar).card : ℝ) := by
    calc
      ∑ J ∈ rt.components Dstar, (Fintype.card ↥J : ℝ)
          = ∑ J ∈ rt.components Dstar, (J.card : ℝ) := by
              apply Finset.sum_congr rfl
              intro J _
              simp
      _ = ((∑ J ∈ rt.components Dstar, J.card : ℕ) : ℝ) := by
              norm_cast
      _ = ((rt.I \ Dstar).card : ℝ) := by
              rw [rt.sum_card_components Dstar]
  have hηδ : (1 / ((k : ℝ) + 1) ^ 2) / (1 / ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hk1]
  have hsum_eq : ∑ J ∈ rt.components Dstar,
        ((Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) /
            (1 / ((k : ℝ) + 1)) + aVal)
      = ((rt.I \ Dstar).card : ℝ) * (1 / ((k : ℝ) + 1)) +
          ((rt.components Dstar).card : ℝ) * aVal := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ J ∈ rt.components Dstar,
          (Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) /
            (1 / ((k : ℝ) + 1))
        = (∑ J ∈ rt.components Dstar, (Fintype.card ↥J : ℝ)) *
            (1 / ((k : ℝ) + 1)) := by
      calc
        ∑ J ∈ rt.components Dstar,
            (Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) /
              (1 / ((k : ℝ) + 1))
            = ∑ J ∈ rt.components Dstar,
                (Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1)) := by
                apply Finset.sum_congr rfl
                intro J _
                have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                field_simp [hk1]
        _ = (∑ J ∈ rt.components Dstar, (Fintype.card ↥J : ℝ)) *
              (1 / ((k : ℝ) + 1)) := by
                rw [Finset.sum_mul]
    have h2 : ∑ J ∈ rt.components Dstar, aVal =
        ((rt.components Dstar).card : ℝ) * aVal := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hsumcard]
  have hkR : (k : ℝ) ≥ (N0 : ℝ) := by exact_mod_cast hk
  have hN0_ge : 4 * (rt.m : ℝ) / c1 ≤ (N0 : ℝ) := by
    dsimp only [N0]
    exact Nat.le_ceil _
  have hk_ge : 4 * (rt.m : ℝ) / c1 ≤ (k : ℝ) := le_trans hN0_ge hkR
  have hmc : 4 * (rt.m : ℝ) ≤ c1 * (k : ℝ) := by
    rw [div_le_iff₀ hc1] at hk_ge
    linarith
  have hfrac : (rt.m : ℝ) / ((k : ℝ) + 1) ≤ c1 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    nlinarith [hmc]
  have haeq : (rt.m : ℝ) * aVal = c1 / 4 := by
    dsimp only [aVal]
    field_simp [ne_of_gt hmR]
  calc
    ∑ J ∈ rt.components Dstar,
        ((Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) /
            (1 / ((k : ℝ) + 1)) + c1 / (4 * (rt.m : ℝ)))
        = ∑ J ∈ rt.components Dstar,
            ((Fintype.card ↥J : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) /
                (1 / ((k : ℝ) + 1)) + aVal) := rfl
    _ = ((rt.I \ Dstar).card : ℝ) * (1 / ((k : ℝ) + 1)) +
          ((rt.components Dstar).card : ℝ) * aVal := hsum_eq
    _ ≤ (rt.m : ℝ) * (1 / ((k : ℝ) + 1)) + (rt.m : ℝ) * aVal := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hIcard_nat
          · apply mul_le_mul_of_nonneg_right _ (le_of_lt haVal)
            exact_mod_cast hcomp_nat
    _ = (rt.m : ℝ) / ((k : ℝ) + 1) + c1 / 4 := by
          rw [mul_one_div, haeq]
    _ ≤ c1 / 4 + c1 / 4 := by linarith
    _ = c1 / 2 := by ring

set_option maxHeartbeats 30000000 in
theorem exists_initial_successor_phase
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hadm : rt.IsAdmissible lam) :
    ∃ (f : ℕ → ℕ) (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
      (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
      (c1 : ℝ),
      StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧ 0 < c1 ∧
      Dstar ≠ rt.I ∧
      ∃ (a : ℝ) (δ' : ℕ → ℝ),
        (0 < a) ∧ (∀ j : ℕ, 0 < δ' j) ∧
        Filter.Tendsto δ' Filter.atTop (𝓝 0) ∧
        ∀ j : ℕ,
          rt.IsPhase (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) Dstar hDstar
            (rt.initialNewKernel (S.B (f j)) (S.hposAt (f j)) (S.hnAt (f j)))
            (rt.initialNewWeightTrunc (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
              (S.hnAt (f j)) Dstar
              (S.acceptanceEventAt (f j) ∩
                LeafCondition.xAssignEvent rt Dstar hDstar (gstar j))
              (rt.innerPhaseLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) Dstar
                (rt.initialNewKernel (S.B (f j)) (S.hposAt (f j)) (S.hnAt (f j))))
              (δ' j))
            (δ' j) a (c1 / 2) := by
  classical
  obtain ⟨f0, Dstar, hDstar, gstar0, c1, hf0, hle0, hc1, hpos0, hDneI, hunsel0⟩ :=
    rt.exists_initial_maximal_strict S hlam hκ hadm
  have hDR : ∀ v ∈ rt.I, 0 < rt.dR v := by
    intro v hv
    exact lt_of_lt_of_le (by norm_num) (hadm.2.1 v hv)
  let P : ℕ → ℕ → Prop := fun j k =>
    ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ q : (↥rt.R → S.W (f0 j)) → S.W (f0 j),
      (S.initialPhaseLawAt (f0 j)).prob
        ((S.acceptanceEventAt (f0 j) ∩
            LeafCondition.xAssignEvent rt Dstar hDstar (gstar0 j)) ∩
          LeafCondition.xvEvent rt v q) ≤ 1 / ((k : ℝ) + 1) ^ 2
  have hP : ∀ k : ℕ, ∀ᶠ j in Filter.atTop, P j k := by
    intro k
    let Scomp : Finset ↥rt.I :=
      Finset.univ.filter (fun v : ↥rt.I => v.1 ∉ Dstar)
    have hper : ∀ v ∈ Scomp, ∀ᶠ j in Filter.atTop,
        ∀ q : (↥rt.R → S.W (f0 j)) → S.W (f0 j),
          (S.initialPhaseLawAt (f0 j)).prob
            ((S.acceptanceEventAt (f0 j) ∩
                LeafCondition.xAssignEvent rt Dstar hDstar (gstar0 j)) ∩
              LeafCondition.xvEvent rt v q) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      intro v hvS
      have hvnot : v.1 ∉ Dstar := by simpa [Scomp] using hvS
      have hε : 0 < 1 / ((k : ℝ) + 1) ^ 2 := by positivity
      obtain ⟨j0, hj0⟩ := hunsel0 v hvnot (1 / ((k : ℝ) + 1) ^ 2) hε
      exact Filter.eventually_atTop.mpr ⟨j0, hj0⟩
    have hfin := eventually_forall_of_eventually Scomp
      (fun v j => ∀ q : (↥rt.R → S.W (f0 j)) → S.W (f0 j),
        (S.initialPhaseLawAt (f0 j)).prob
          ((S.acceptanceEventAt (f0 j) ∩
              LeafCondition.xAssignEvent rt Dstar hDstar (gstar0 j)) ∩
            LeafCondition.xvEvent rt v q) ≤ 1 / ((k : ℝ) + 1) ^ 2) hper
    filter_upwards [hfin] with j hj
    intro v hv q
    exact hj v (by simpa [Scomp] using hv) q
  obtain ⟨g, hg, hgle, hgP⟩ :=
    exists_subsequence_of_forall_eventually (P := P) hP
  obtain ⟨N0, hN0⟩ := rt.initial_small_sum_bound Dstar hDstar c1 hc1
  let aVal : ℝ := c1 / (4 * (rt.m : ℝ))
  have haVal : 0 < aVal := by
    dsimp only [aVal]
    exact div_pos hc1 (mul_pos (by norm_num) (by exact_mod_cast rt.m_pos))
  let F : ℕ → ℕ := fun j => f0 (g (j + N0))
  let G : ∀ j : ℕ, (↥rt.R → S.W (F j)) → (↥Dstar → S.W (F j)) :=
    fun j => gstar0 (g (j + N0))
  let δ' : ℕ → ℝ := fun j => 1 / ((((j + N0 : ℕ) : ℝ)) + 1)
  have hF : StrictMono F :=
    hf0.comp (hg.comp (strictMono_id.add_const N0))
  have hFle : ∀ j : ℕ, j ≤ F j := by
    intro j
    exact le_trans (Nat.le_add_right j N0)
      (le_trans (hgle (j + N0)) (hle0 (g (j + N0))))
  have hδpos : ∀ j : ℕ, 0 < δ' j := by
    intro j
    dsimp only [δ']
    positivity
  have hδtend : Filter.Tendsto δ' Filter.atTop (𝓝 0) := by
    have hbase : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hshift : Filter.Tendsto (fun j : ℕ => j + N0) Filter.atTop Filter.atTop := by
      simpa [add_comm] using Filter.tendsto_add_atTop_nat N0
    have h := hbase.comp hshift
    simpa [δ', Nat.cast_add, Function.comp_def] using h
  refine ⟨F, Dstar, hDstar, G, c1, hF, hFle, hc1, hDneI, aVal, δ',
    haVal, hδpos, hδtend, ?_⟩
  intro j
  let k : ℕ := j + N0
  let n : ℕ := F j
  let B : BipartiteHost (S.W n) := S.B n
  have hn : 0 < B.n := S.hnAt n
  let hH : Finset (rt.Sample (S.W n)) :=
    S.acceptanceEventAt n ∩ LeafCondition.xAssignEvent rt Dstar hDstar (G j)
  have hHinit : hH ⊆ rt.initialAcceptanceEvent B := by
    dsimp only [hH, B]
    exact Finset.inter_subset_left
  have hHsub : hH ⊆ LeafCondition.xAssignEvent rt Dstar hDstar (G j) := by
    dsimp only [hH]
    exact Finset.inter_subset_right
  have hHge : c1 ≤ (S.initialPhaseLawAt n).prob hH := by
    simpa [hH, n, F, G, k] using hpos0 (g k)
  have hUnsel : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar)
      (v : ↥J) (q : (↥rt.R → S.W n) → S.W n),
      (S.initialPhaseLawAt n).prob
        (hH ∩ Finset.univ.filter (fun ω : rt.Sample (S.W n) =>
          rt.localX hJ ω v = q ω.2)) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro J hJ v q
    have hvnot : (⟨v.1, rt.component_subset_I hJ v.2⟩ : ↥rt.I).1 ∉ Dstar := by
      have hmem := rt.component_subset_I_sdiff hJ v.2
      exact (Finset.mem_sdiff.mp hmem).2
    have hbound := hgP k ⟨v.1, rt.component_subset_I hJ v.2⟩ hvnot q
    have hxv : LeafCondition.xvEvent rt ⟨v.1, rt.component_subset_I hJ v.2⟩ q =
        Finset.univ.filter (fun ω : rt.Sample (S.W n) =>
          rt.localX hJ ω v = q ω.2) := by
      ext ω
      rfl
    rw [hxv] at hbound
    simpa [hH, n, F, G, k, Finset.inter_assoc] using hbound
  have hSmall := hN0 k (by omega)
  have hprob := rt.initial_phaseEvent_prob_ge B (S.hposAt n) (S.hEAt n) hn
    Dstar hDstar hDR hH (G j) c1 (1 / ((k : ℝ) + 1) ^ 2) (δ' j) aVal
    hc1 (hδpos j) (haVal) hHsub hHinit hHge hUnsel hSmall
  exact rt.initialNewPhase_isPhase B (S.hposAt n) (S.hEAt n) hn Dstar hDstar
    hH hHinit (δ' j) aVal (c1 / 2) (hδpos j) haVal (by linarith) hprob

end LeafRootedTree

end LeafCondition
