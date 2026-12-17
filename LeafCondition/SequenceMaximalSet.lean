import LeafCondition.Counterexample
import LeafCondition.MaximalSet

/-!
# Maximal predictor sets along a counterexample sequence

This file formalizes the first half of Lemma 4.1 in the sequence form: a subset
`D' ⊆ I` is admissible when some sequence of predictors `g_n` together with a
fixed positive `ε` has
`P_n(A_n ∩ {X_{D'} = g_n(W_n)}) ≥ ε`
for infinitely many `n`.  A set of maximal cardinality among the admissible
sets is chosen.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset is admissible along the counterexample sequence when a fixed
positive probability lower bound holds infinitely often. -/
noncomputable def AdmissibleSet {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam) (D' : Finset V) : Prop :=
  ∃ (hDI' : D' ⊆ rt.I)
    (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n))
    (ε : ℝ),
    0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (S.initialPhaseLawAt n).prob
        (S.acceptanceEventAt n ∩ xAssignEvent rt D' hDI' (g n))

/-- The empty set is admissible if the acceptance event has a uniform positive
lower bound infinitely often. -/
lemma empty_admissible {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (S.initialPhaseLawAt n).prob (S.acceptanceEventAt n)) :
    AdmissibleSet S (∅ : Finset V) := by
  classical
  rcases hA with ⟨ε, hε, hinf⟩
  let g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥(∅ : Finset V) → S.W n) :=
    fun _ _ d => (Finset.notMem_empty d.1 d.2).elim
  refine ⟨Finset.empty_subset rt.I, g, ε, hε, ?_⟩
  intro n0
  obtain ⟨n, hn, hprob⟩ := hinf n0
  refine ⟨n, hn, ?_⟩
  rw [xAssignEvent_empty rt (g n)]
  simpa only [Finset.inter_univ] using hprob

/-- Maximal admissible predictor set along a counterexample sequence. -/
lemma exists_maximal_admissible {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (S.initialPhaseLawAt n).prob (S.acceptanceEventAt n)) :
    ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
      (gstar : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dstar → S.W n))
      (ε : ℝ), 0 < ε ∧
      (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
        ε ≤ (S.initialPhaseLawAt n).prob
          (S.acceptanceEventAt n ∩ xAssignEvent rt Dstar hDstar (gstar n))) ∧
      ∀ (D' : Finset V) (hDI' : D' ⊆ rt.I)
        (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n)) (ε' : ℝ),
        0 < ε' →
        (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
          ε' ≤ (S.initialPhaseLawAt n).prob
            (S.acceptanceEventAt n ∩ xAssignEvent rt D' hDI' (g n))) →
        D'.card ≤ Dstar.card := by
  classical
  let Fam : Finset (Finset V) :=
    rt.I.powerset.filter (fun D' => AdmissibleSet S D')
  have hFam_nonempty : Fam.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset rt.I),
      empty_admissible S hA⟩
  obtain ⟨Dstar, hDstar_mem, hmax⟩ :=
    Finset.exists_max_image Fam (fun D' => D'.card) hFam_nonempty
  rw [Finset.mem_filter] at hDstar_mem
  obtain ⟨hDstar_sub_mem, hAdm⟩ := hDstar_mem
  obtain ⟨hDstar, gstar, ε, hε, hinf⟩ := hAdm
  refine ⟨Dstar, hDstar, gstar, ε, hε, hinf, ?_⟩
  intro D' hDI' g ε' hε' hD'
  have hD'Fam : D' ∈ Fam := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr hDI', hDI', g, ε', hε', hD'⟩
  exact hmax D' hD'Fam

lemma exists_subsequence_of_forall_often {P : ℕ → Prop}
    (h : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ P n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ j, j ≤ f j) ∧ ∀ j, P (f j) := by
  classical
  let f : ℕ → ℕ :=
    Nat.rec (Classical.choose (h 0))
      (fun j m => Classical.choose (h (max (m + 1) (j + 1))))
  have hf0 : f 0 = Classical.choose (h 0) := rfl
  have hfsucc : ∀ j : ℕ,
      f (j + 1) = Classical.choose (h (max (f j + 1) (j + 1))) := fun _ => rfl
  have hstep : ∀ j : ℕ, f j + 1 ≤ f (j + 1) ∧ j + 1 ≤ f (j + 1) := by
    intro j
    rw [hfsucc]
    have hspec := Classical.choose_spec (h (max (f j + 1) (j + 1)))
    exact ⟨(le_max_left _ _).trans hspec.1, (le_max_right _ _).trans hspec.1⟩
  have hle : ∀ j : ℕ, j ≤ f j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (hstep j).2
  have hP : ∀ j : ℕ, P (f j) := by
    intro j
    cases j with
    | zero =>
        rw [hf0]
        exact (Classical.choose_spec (h 0)).2
    | succ j =>
        rw [hfsucc]
        exact (Classical.choose_spec (h (max (f j + 1) (j + 1)))).2
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun j => by
    have := hstep j
    omega
  exact ⟨f, hmono, hle, hP⟩

/-- The sequence version of the unselected condition following from the
maximality of an admissible predictor set. -/
lemma maximal_admissible_unselected {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    {Dstar : Finset V} (hDstar : Dstar ⊆ rt.I)
    (gstar : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dstar → S.W n))
    (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (S.initialPhaseLawAt n).prob
        (S.acceptanceEventAt n ∩ xAssignEvent rt Dstar hDstar (gstar n)))
    (hmax : ∀ (D' : Finset V) (hDI' : D' ⊆ rt.I)
      (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n)) (ε' : ℝ),
      0 < ε' →
      (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
        ε' ≤ (S.initialPhaseLawAt n).prob
          (S.acceptanceEventAt n ∩ xAssignEvent rt D' hDI' (g n))) →
      D'.card ≤ Dstar.card) :
    ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
      ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ q : (↥rt.R → S.W n) → S.W n,
        (S.initialPhaseLawAt n).prob
          (S.acceptanceEventAt n ∩ xAssignEvent rt Dstar hDstar (gstar n) ∩
            xvEvent rt v q) ≤ ε' := by
  classical
  intro v hvnot ε' hε'
  by_contra h
  push_neg at h
  let Dplus : Finset V := Dstar ∪ {v.1}
  let hDplus_sub : Dplus ⊆ rt.I :=
    Finset.union_subset hDstar (Finset.singleton_subset_iff.mpr v.2)
  let gplus : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dplus → S.W n) :=
    fun n =>
      if hq : ∃ q : (↥rt.R → S.W n) → S.W n,
          ε' < (S.initialPhaseLawAt n).prob
            (S.acceptanceEventAt n ∩ xAssignEvent rt Dstar hDstar (gstar n) ∩
              xvEvent rt v q) then
        xAssignExtend rt Dstar hDstar v (gstar n) (Classical.choose hq)
      else
        fun _ _ => LeafRootedTree.defaultU (S.B n) (S.hnAt n)
  have hDplus_inf : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε' ≤ (S.initialPhaseLawAt n).prob
        (S.acceptanceEventAt n ∩ xAssignEvent rt Dplus hDplus_sub (gplus n)) := by
    intro n0
    obtain ⟨n, hn, q, hqprob⟩ := h n0
    refine ⟨n, hn, ?_⟩
    have hex : ∃ q : (↥rt.R → S.W n) → S.W n,
        ε' < (S.initialPhaseLawAt n).prob
          (S.acceptanceEventAt n ∩ xAssignEvent rt Dstar hDstar (gstar n) ∩
            xvEvent rt v q) := ⟨q, hqprob⟩
    have hgplus : gplus n =
        xAssignExtend rt Dstar hDstar v (gstar n) (Classical.choose hex) := by
      dsimp only [gplus]
      rw [dif_pos hex]
    rw [hgplus, xAssignEvent_extend rt Dstar hDstar v hvnot]
    rw [← Finset.inter_assoc]
    exact le_of_lt (Classical.choose_spec hex)
  have hcard := hmax Dplus hDplus_sub gplus ε' hε' hDplus_inf
  have hdisj : Disjoint Dstar ({v.1} : Finset V) := by
    rw [Finset.disjoint_singleton_right]
    exact hvnot
  have hcardplus : Dplus.card = Dstar.card + 1 := by
    dsimp only [Dplus]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

/-- The sequence form of Lemma 4.1: after passing to a subsequence, there is a
maximal admissible predictor set with a fixed positive lower bound and the
unselected condition for every vertex outside it. -/
lemma exists_subsequence_maximal_unselected {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (S.initialPhaseLawAt n).prob (S.acceptanceEventAt n)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤ (S.initialPhaseLawAt (f j)).prob
          (S.acceptanceEventAt (f j) ∩
            xAssignEvent rt Dstar hDstar (gstar j))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (S.initialPhaseLawAt (f j)).prob
                (S.acceptanceEventAt (f j) ∩
                  xAssignEvent rt Dstar hDstar (gstar j) ∩ xvEvent rt v q) ≤ ε' := by
  classical
  obtain ⟨Dstar, hDstar, gstar0, ε, hε, hinf, hmax⟩ :=
    exists_maximal_admissible S hA
  obtain ⟨f, hf, hle, hbound⟩ := exists_subsequence_of_forall_often hinf
  refine ⟨f, hf, hle, Dstar, hDstar, fun j => gstar0 (f j), ε, hε, hbound, ?_⟩
  intro v hvnot ε' hε'
  obtain ⟨n0, hn0⟩ := maximal_admissible_unselected S hDstar gstar0 ε hε hinf hmax
    v hvnot ε' hε'
  refine ⟨n0, ?_⟩
  intro j hj
  have hfj : n0 ≤ f j := le_trans hj (hle j)
  exact hn0 (f j) hfj

/-- The sequence form of Lemma 4.1 without an extra acceptance hypothesis: the
acceptance lower bound is derived from the growth of the average degree. -/
lemma exists_subsequence_maximal_unselected_of_sequence {rt : LeafRootedTree V}
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤ (S.initialPhaseLawAt (f j)).prob
          (S.acceptanceEventAt (f j) ∩
            xAssignEvent rt Dstar hDstar (gstar j))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (S.initialPhaseLawAt (f j)).prob
                (S.acceptanceEventAt (f j) ∩
                  xAssignEvent rt Dstar hDstar (gstar j) ∩ xvEvent rt v q) ≤ ε' :=
  exists_subsequence_maximal_unselected S (S.acceptance_lower_bound hlam hκ)

end LeafCondition
