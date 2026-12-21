import LeafCondition.SequenceMaximalSet

/-! # Generic maximal admissible predictor sets along a sequence

This file generalizes the sequence maximal-set argument of Lemma 4.1 to an
arbitrary sequence of sample types, finite probability laws `μ n`, and events
`A n` on the counterexample hosts.  It is intended for the extended acceptance
laws of a general phase in the phase-step argument (Lemma 4.2).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset is admissible for the sequence of laws `μ` and events `A` if some
sequence of predictors gives a fixed positive probability lower bound
infinitely often.  The sample type `α n` is projected to the basic sample by
`π n`. -/
noncomputable def AdmissibleSetFor {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (D' : Finset V) : Prop := by
  classical
  exact ∃ (hDI' : D' ⊆ rt.I)
    (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n))
    (ε : ℝ), 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (μ n).prob (A n ∩ Finset.univ.filter
        (fun s : α n => π n s ∈ xAssignEvent rt D' hDI' (g n)))

lemma empty_admissible_for {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ε ≤ (μ n).prob (A n)) :
    AdmissibleSetFor S π μ A (∅ : Finset V) := by
  classical
  rcases hA with ⟨ε, hε, hinf⟩
  let g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥(∅ : Finset V) → S.W n) :=
    fun _ _ d => (Finset.notMem_empty d.1 d.2).elim
  refine ⟨Finset.empty_subset rt.I, g, ε, hε, ?_⟩
  intro n0
  obtain ⟨n, hn, hprob⟩ := hinf n0
  refine ⟨n, hn, ?_⟩
  have huniv : Finset.univ.filter
      (fun s : α n => π n s ∈
        xAssignEvent rt (∅ : Finset V) (Finset.empty_subset rt.I) (g n)) =
      (Finset.univ : Finset (α n)) := by
    ext s
    simp [xAssignEvent_empty]
  rw [huniv, Finset.inter_univ]
  exact hprob

lemma exists_maximal_admissible_for {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ε ≤ (μ n).prob (A n)) :
    ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
      (gstar : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dstar → S.W n))
      (ε : ℝ), 0 < ε ∧
      (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
        ε ≤ (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈ xAssignEvent rt Dstar hDstar (gstar n)))) ∧
      ∀ (D' : Finset V) (hDI' : D' ⊆ rt.I)
        (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n)) (ε' : ℝ),
        0 < ε' →
        (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
          ε' ≤ (μ n).prob (A n ∩ Finset.univ.filter
            (fun s : α n => π n s ∈ xAssignEvent rt D' hDI' (g n)))) →
        D'.card ≤ Dstar.card := by
  classical
  let Fam : Finset (Finset V) :=
    rt.I.powerset.filter (fun D' => AdmissibleSetFor S π μ A D')
  have hFam_nonempty : Fam.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset rt.I),
      empty_admissible_for S π μ A hA⟩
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

lemma maximal_admissible_unselected_for {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    {Dstar : Finset V} (hDstar : Dstar ⊆ rt.I)
    (gstar : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dstar → S.W n))
    (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (μ n).prob (A n ∩ Finset.univ.filter
        (fun s : α n => π n s ∈ xAssignEvent rt Dstar hDstar (gstar n))))
    (hmax : ∀ (D' : Finset V) (hDI' : D' ⊆ rt.I)
      (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n)) (ε' : ℝ),
      0 < ε' →
      (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
        ε' ≤ (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈ xAssignEvent rt D' hDI' (g n)))) →
      D'.card ≤ Dstar.card) :
    ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
      ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ q : (↥rt.R → S.W n) → S.W n,
        (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
          Finset.univ.filter (fun s : α n => π n s ∈ xvEvent rt v q)) ≤ ε' := by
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
          ε' < (μ n).prob (A n ∩ Finset.univ.filter
            (fun s : α n => π n s ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
            Finset.univ.filter (fun s : α n => π n s ∈ xvEvent rt v q)) then
        xAssignExtend rt Dstar hDstar v (gstar n) (Classical.choose hq)
      else
        fun _ _ => LeafRootedTree.defaultU (S.B n) (S.hnAt n)
  have hDplus_inf : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε' ≤ (μ n).prob (A n ∩ Finset.univ.filter
        (fun s : α n => π n s ∈ xAssignEvent rt Dplus hDplus_sub (gplus n))) := by
    intro n0
    obtain ⟨n, hn, q, hqprob⟩ := h n0
    refine ⟨n, hn, ?_⟩
    have hex : ∃ q : (↥rt.R → S.W n) → S.W n,
        ε' < (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
          Finset.univ.filter (fun s : α n => π n s ∈ xvEvent rt v q)) := ⟨q, hqprob⟩
    have hgplus : gplus n =
        xAssignExtend rt Dstar hDstar v (gstar n) (Classical.choose hex) := by
      dsimp only [gplus]
      rw [dif_pos hex]
    have hEvent : Finset.univ.filter
        (fun s : α n => π n s ∈
          xAssignEvent rt Dplus hDplus_sub (gplus n)) =
        Finset.univ.filter
          (fun s : α n => π n s ∈ xAssignEvent rt Dstar hDstar (gstar n)) ∩
        Finset.univ.filter
          (fun s : α n => π n s ∈ xvEvent rt v (Classical.choose hex)) := by
      rw [hgplus]
      ext s
      rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
      rw [xAssignEvent_extend rt Dstar hDstar v hvnot (gstar n) (Classical.choose hex)]
      simp only [Finset.mem_univ, true_and, Finset.mem_inter]
    rw [hEvent, ← Finset.inter_assoc]
    exact le_of_lt (Classical.choose_spec hex)
  have hcard := hmax Dplus hDplus_sub gplus ε' hε' hDplus_inf
  have hdisj : Disjoint Dstar ({v.1} : Finset V) := by
    rw [Finset.disjoint_singleton_right]
    exact hvnot
  have hcardplus : Dplus.card = Dstar.card + 1 := by
    dsimp only [Dplus]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

lemma exists_subsequence_maximal_unselected_for {rt : LeafRootedTree V}
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ε ≤ (μ n).prob (A n)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤ (μ (f j)).prob (A (f j) ∩ Finset.univ.filter
          (fun s : α (f j) =>
            π (f j) s ∈ xAssignEvent rt Dstar hDstar (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (μ (f j)).prob (A (f j) ∩ Finset.univ.filter
                (fun s : α (f j) =>
                  π (f j) s ∈ xAssignEvent rt Dstar hDstar (gstar j)) ∩
                Finset.univ.filter
                  (fun s : α (f j) => π (f j) s ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  obtain ⟨Dstar, hDstar, gstar0, ε, hε, hinf, hmax⟩ :=
    exists_maximal_admissible_for S π μ A hA
  obtain ⟨f, hf, hle, hbound⟩ := exists_subsequence_of_forall_often hinf
  refine ⟨f, hf, hle, Dstar, hDstar, fun j => gstar0 (f j), ε, hε, hbound, ?_⟩
  intro v hvnot ε' hε'
  obtain ⟨n0, hn0⟩ := maximal_admissible_unselected_for S π μ A hDstar gstar0 ε hε
    hinf hmax v hvnot ε' hε'
  refine ⟨n0, ?_⟩
  intro j hj
  have hfj : n0 ≤ f j := le_trans hj (hle j)
  exact hn0 (f j) hfj

end LeafCondition
