import LeafCondition.EmbeddingDefs
import LeafCondition.PhaseUpdate

/-!
# Counterexample sequences for the embedding proposition

This file packages a counterexample to Proposition 2.8: a sequence of
near-regular bipartite hosts with sizes tending to infinity, the required
edge/power lower bound, and no class-preserving copy of the `k`-fold rooted
blow-up.
-/

namespace LeafCondition

open scoped BigOperators

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A counterexample sequence for the embedding proposition. -/
structure CounterexampleSequence (rt : LeafRootedTree V) (k : ℕ) (κ lam : ℝ) where
  W : ℕ → Type u
  instF : ∀ n, Fintype (W n)
  instD : ∀ n, DecidableEq (W n)
  B : ∀ n, @BipartiteHost (W n) (instF n) (instD n)
  nearRegular : ∀ n : ℕ, (B n).IsNearRegular κ
  n_ge : ∀ n : ℕ, n + 1 ≤ (B n).n
  p_lam : ∀ n : ℕ, ((n : ℝ) + 1) ≤ (B n).n * ((B n).p ^ lam)
  noCopy : ∀ n : ℕ, ¬ HasClassPreservingCopy rt k (B n)

instance {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    Fintype (S.W n) := S.instF n

instance {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    DecidableEq (S.W n) := S.instD n

lemma CounterexampleSequence.hnAt {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    0 < (S.B n).n :=
  lt_of_lt_of_le (Nat.succ_pos n) (S.n_ge n)

lemma CounterexampleSequence.hposAt {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    ∀ v : S.W n, 0 < deg (S.B n).G v :=
  fun v => (S.B n).deg_pos_of_nearRegular (S.nearRegular n) v

lemma CounterexampleSequence.hEAt {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    0 < ecard (S.B n).G :=
  (S.B n).edge_pos_of_nearRegular (S.nearRegular n) (S.hnAt n)

/-- The initial phase law on the `n`-th host of a counterexample sequence. -/
noncomputable def CounterexampleSequence.initialPhaseLawAt
    {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    FinProb (rt.Sample (S.W n)) :=
  rt.innerPhaseLaw (S.B n) (S.hposAt n) (S.hEAt n) rt.I
    (rt.initialKernel (S.B n) (S.hnAt n))

/-- The acceptance event on the `n`-th host of a counterexample sequence. -/
noncomputable def CounterexampleSequence.acceptanceEventAt
    {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (n : ℕ) :
    Finset (rt.Sample (S.W n)) :=
  rt.initialAcceptanceEvent (S.B n)

/-- The average degree of the hosts in a counterexample sequence grows at
least linearly. -/
lemma CounterexampleSequence.avgDegree_ge {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam) (hlam : 1 < lam)
    (n : ℕ) : (n : ℝ) + 1 ≤ (S.B n).avgDegree := by
  have hN : 0 < ((S.B n).n : ℝ) := by exact_mod_cast S.hnAt n
  have hNge : (n : ℝ) + 1 ≤ ((S.B n).n : ℝ) := by exact_mod_cast S.n_ge n
  have hcond : (n : ℝ) + 1 ≤ (S.B n).n * ((S.B n).p ^ lam) := S.p_lam n
  have hlampos : 0 < lam := by linarith
  have hlam1 : 0 < lam - 1 := by linarith
  have hbase_pos : 0 < (n : ℝ) + 1 := by positivity
  have hd_nonneg : 0 ≤ (S.B n).avgDegree := by
    unfold BipartiteHost.avgDegree
    exact div_nonneg (by positivity) (le_of_lt hN)
  have hNdiv : ((S.B n).n : ℝ) ^ lam / ((S.B n).n : ℝ) =
      ((S.B n).n : ℝ) ^ (lam - 1) := by
    calc
      ((S.B n).n : ℝ) ^ lam / ((S.B n).n : ℝ) =
          ((S.B n).n : ℝ) ^ lam / ((S.B n).n : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = ((S.B n).n : ℝ) ^ (lam - 1) :=
        (Real.rpow_sub hN lam 1).symm
  have hcond' : (n : ℝ) + 1 ≤ (S.B n).avgDegree ^ lam /
      ((S.B n).n : ℝ) ^ (lam - 1) := by
    have h1 : ((S.B n).n : ℝ) *
        (((S.B n).avgDegree / ((S.B n).n : ℝ)) ^ lam) =
        (S.B n).avgDegree ^ lam / ((S.B n).n : ℝ) ^ (lam - 1) := by
      rw [Real.div_rpow hd_nonneg (le_of_lt hN)]
      calc
        ((S.B n).n : ℝ) * ((S.B n).avgDegree ^ lam / ((S.B n).n : ℝ) ^ lam) =
            (((S.B n).n : ℝ) / ((S.B n).n : ℝ) ^ lam) *
              (S.B n).avgDegree ^ lam := by ring
        _ = (1 / (((S.B n).n : ℝ) ^ lam / ((S.B n).n : ℝ))) *
              (S.B n).avgDegree ^ lam := by
          congr 1
          field_simp [ne_of_gt hN]
        _ = (1 / ((S.B n).n : ℝ) ^ (lam - 1)) *
              (S.B n).avgDegree ^ lam := by rw [hNdiv]
        _ = (S.B n).avgDegree ^ lam / ((S.B n).n : ℝ) ^ (lam - 1) := by ring
    have hp : (S.B n).p = (S.B n).avgDegree / ((S.B n).n : ℝ) := rfl
    rw [hp, h1] at hcond
    exact hcond
  have hNpow_pos : 0 < ((S.B n).n : ℝ) ^ (lam - 1) :=
    Real.rpow_pos_of_pos hN _
  have h4 : ((n : ℝ) + 1) * ((S.B n).n : ℝ) ^ (lam - 1) ≤
      (S.B n).avgDegree ^ lam := by
    rw [le_div_iff₀ hNpow_pos] at hcond'
    exact hcond'
  have hNpow_ge : ((n : ℝ) + 1) ^ (lam - 1) ≤
      ((S.B n).n : ℝ) ^ (lam - 1) :=
    Real.rpow_le_rpow (le_of_lt hbase_pos) hNge (le_of_lt hlam1)
  have h5 : ((n : ℝ) + 1) ^ lam ≤ (S.B n).avgDegree ^ lam := by
    have hbase_lam : ((n : ℝ) + 1) ^ lam =
        ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (lam - 1) := by
      have h := Real.rpow_add hbase_pos (lam - 1) 1
      have hexp : (lam - 1) + 1 = lam := by ring
      rw [hexp, Real.rpow_one] at h
      rw [h]
      ring
    calc
      ((n : ℝ) + 1) ^ lam = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (lam - 1) :=
        hbase_lam
      _ ≤ ((n : ℝ) + 1) * ((S.B n).n : ℝ) ^ (lam - 1) :=
        mul_le_mul_of_nonneg_left hNpow_ge (le_of_lt hbase_pos)
      _ ≤ (S.B n).avgDegree ^ lam := h4
  exact (Real.rpow_le_rpow_iff (le_of_lt hbase_pos) hd_nonneg hlampos).mp h5

/-- The acceptance event of a counterexample sequence has a uniform positive
lower bound infinitely often. -/
lemma CounterexampleSequence.acceptance_lower_bound {rt : LeafRootedTree V}
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (S.initialPhaseLawAt n).prob (S.acceptanceEventAt n) := by
  classical
  let D : ℝ := 2 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2
  let N0 : ℕ := Nat.ceil (2 * D)
  have hN0 : 2 * D ≤ (N0 : ℝ) := by
    dsimp only [N0]
    exact Nat.le_ceil _
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro n0
  refine ⟨max n0 N0, le_max_left _ _, ?_⟩
  have hnN0 : N0 ≤ max n0 N0 := le_max_right _ _
  have hnD : 2 * D ≤ ((max n0 N0 : ℕ) : ℝ) :=
    le_trans hN0 (by exact_mod_cast hnN0)
  have hd_ge : ((max n0 N0 : ℕ) : ℝ) + 1 ≤ (S.B (max n0 N0)).avgDegree :=
    S.avgDegree_ge hlam (max n0 N0)
  have hd_large : 2 * D ≤ (S.B (max n0 N0)).avgDegree := by linarith
  have hdpos : 0 < (S.B (max n0 N0)).avgDegree := by linarith
  have hratio : D / (S.B (max n0 N0)).avgDegree ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hdpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hhalf : (1 : ℝ) / 2 ≤ 1 - D / (S.B (max n0 N0)).avgDegree := by linarith
  have hbound := rt.initialAcceptanceEvent_prob_ge (S.B (max n0 N0))
    (S.hposAt (max n0 N0)) (S.hEAt (max n0 N0)) (S.nearRegular (max n0 N0))
    (S.hnAt (max n0 N0)) hκ
  have hboundD : 1 - D / (S.B (max n0 N0)).avgDegree ≤
      (S.initialPhaseLawAt (max n0 N0)).prob
        (S.acceptanceEventAt (max n0 N0)) := by
    change 1 - (2 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2) /
        (S.B (max n0 N0)).avgDegree ≤
      (rt.innerPhaseLaw (S.B (max n0 N0)) (S.hposAt (max n0 N0))
        (S.hEAt (max n0 N0)) rt.I
        (rt.initialKernel (S.B (max n0 N0)) (S.hnAt (max n0 N0)))).prob
        (rt.initialAcceptanceEvent (S.B (max n0 N0)))
    exact hbound
  exact le_trans hhalf hboundD

/-- The negation of the embedding proposition produces a counterexample
sequence. -/
lemma exists_counterexampleSequence_of_not_proposition_2_8
    (rt : LeafRootedTree V) (k : ℕ) (κ lam : ℝ)
    (hnot : ¬ ∃ n0 : ℕ, ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (B : BipartiteHost W),
        B.IsNearRegular κ → n0 ≤ B.n → M0 ≤ (B.n : ℝ) * (B.p ^ lam) →
        HasClassPreservingCopy rt k B) :
    Nonempty (CounterexampleSequence.{u} rt k κ lam) := by
  classical
  have hseq : ∀ n : ℕ, ∃ (W : Type u) (instF : Fintype W) (instD : DecidableEq W)
      (B : @BipartiteHost W instF instD),
      (B.IsNearRegular κ ∧ n + 1 ≤ B.n ∧ ((n : ℝ) + 1) ≤ (B.n : ℝ) * (B.p ^ lam) ∧
        ¬ HasClassPreservingCopy rt k B) := by
    intro n
    by_contra h
    apply hnot
    refine ⟨n + 1, (n : ℝ) + 1, by positivity, ?_⟩
    intro W instF instD B hnr hn hM
    by_contra hcopy
    exact h ⟨W, instF, instD, B, hnr, hn, hM, hcopy⟩
  choose W instF instD B hprop using hseq
  let S : CounterexampleSequence.{u} rt k κ lam :=
    { W := W
      instF := instF
      instD := instD
      B := B
      nearRegular := fun n => (hprop n).1
      n_ge := fun n => (hprop n).2.1
      p_lam := fun n => (hprop n).2.2.1
      noCopy := fun n => (hprop n).2.2.2 }
  exact ⟨S⟩

end LeafCondition
