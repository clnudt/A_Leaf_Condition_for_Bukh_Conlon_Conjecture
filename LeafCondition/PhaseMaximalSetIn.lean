import LeafCondition.PhaseMaximalSet

/-! # Maximal admissible sets inside a fixed pending set

The maximal-set argument of Lemma 4.1 restricted to subsets of a fixed pending
set `D`.  This is the form needed for the general phase step: the maximal set
`D^star` is then automatically contained in `D`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Admissibility restricted to subsets of `D`. -/
noncomputable def AdmissibleSetForIn {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (D : Finset V) (hDI : D ⊆ rt.I) (D' : Finset V) : Prop := by
  classical
  exact ∃ (hD' : D' ⊆ D)
    (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n))
    (ε : ℝ), 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (μ n).prob (A n ∩ Finset.univ.filter
        (fun s : α n => π n s ∈ xAssignEvent rt D' (hD'.trans hDI) (g n)))

lemma empty_admissible_for_in {rt : LeafRootedTree V} {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (D : Finset V) (hDI : D ⊆ rt.I)
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ε ≤ (μ n).prob (A n)) :
    AdmissibleSetForIn S π μ A D hDI (∅ : Finset V) := by
  classical
  rcases hA with ⟨ε, hε, hinf⟩
  let g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥(∅ : Finset V) → S.W n) :=
    fun _ _ d => (Finset.notMem_empty d.1 d.2).elim
  refine ⟨Finset.empty_subset D, g, ε, hε, ?_⟩
  intro n0
  obtain ⟨n, hn, hprob⟩ := hinf n0
  refine ⟨n, hn, ?_⟩
  have huniv : Finset.univ.filter
      (fun s : α n => π n s ∈
        xAssignEvent rt (∅ : Finset V)
          ((Finset.empty_subset D).trans hDI) (g n)) =
      (Finset.univ : Finset (α n)) := by
    ext s
    simp [xAssignEvent_empty]
  rw [huniv, Finset.inter_univ]
  exact hprob

lemma exists_maximal_admissible_for_in {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (D : Finset V) (hDI : D ⊆ rt.I)
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ε ≤ (μ n).prob (A n)) :
    ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ D)
      (gstar : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dstar → S.W n))
      (ε : ℝ), 0 < ε ∧
      (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
        ε ≤ (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈
            xAssignEvent rt Dstar (hDstar.trans hDI) (gstar n)))) ∧
      ∀ (D' : Finset V) (hD' : D' ⊆ D)
        (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n)) (ε' : ℝ),
        0 < ε' →
        (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
          ε' ≤ (μ n).prob (A n ∩ Finset.univ.filter
            (fun s : α n => π n s ∈
              xAssignEvent rt D' (hD'.trans hDI) (g n)))) →
        D'.card ≤ Dstar.card := by
  classical
  let Fam : Finset (Finset V) :=
    D.powerset.filter (fun D' => AdmissibleSetForIn S π μ A D hDI D')
  have hFam_nonempty : Fam.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset D),
      empty_admissible_for_in S π μ A D hDI hA⟩
  obtain ⟨Dstar, hDstar_mem, hmax⟩ :=
    Finset.exists_max_image Fam (fun D' => D'.card) hFam_nonempty
  rw [Finset.mem_filter] at hDstar_mem
  obtain ⟨hDstar_sub_mem, hAdm⟩ := hDstar_mem
  obtain ⟨hDstar, gstar, ε, hε, hinf⟩ := hAdm
  refine ⟨Dstar, hDstar, gstar, ε, hε, hinf, ?_⟩
  intro D' hD' g ε' hε' hInf'
  have hD'Fam : D' ∈ Fam := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr hD', hD', g, ε', hε', hInf'⟩
  exact hmax D' hD'Fam

lemma maximal_admissible_unselected_for_in {rt : LeafRootedTree V} {k : ℕ}
    {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    {D : Finset V} (hDI : D ⊆ rt.I)
    {Dstar : Finset V} (hDstar : Dstar ⊆ D)
    (gstar : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dstar → S.W n))
    (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε ≤ (μ n).prob (A n ∩ Finset.univ.filter
        (fun s : α n => π n s ∈
          xAssignEvent rt Dstar (hDstar.trans hDI) (gstar n))))
    (hmax : ∀ (D' : Finset V) (hD' : D' ⊆ D)
      (g : ∀ n : ℕ, (↥rt.R → S.W n) → (↥D' → S.W n)) (ε' : ℝ),
      0 < ε' →
      (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
        ε' ≤ (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈
            xAssignEvent rt D' (hD'.trans hDI) (g n)))) →
      D'.card ≤ Dstar.card) :
    ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
      ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ q : (↥rt.R → S.W n) → S.W n,
        (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈
            xAssignEvent rt Dstar (hDstar.trans hDI) (gstar n)) ∩
          Finset.univ.filter (fun s : α n => π n s ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  intro v hvD hvnot ε' hε'
  by_contra h
  push_neg at h
  let Dplus : Finset V := Dstar ∪ {v.1}
  let hDplus : Dplus ⊆ D :=
    Finset.union_subset hDstar (Finset.singleton_subset_iff.mpr hvD)
  let gplus : ∀ n : ℕ, (↥rt.R → S.W n) → (↥Dplus → S.W n) :=
    fun n =>
      if hq : ∃ q : (↥rt.R → S.W n) → S.W n,
          ε' < (μ n).prob (A n ∩ Finset.univ.filter
            (fun s : α n => π n s ∈
              xAssignEvent rt Dstar (hDstar.trans hDI) (gstar n)) ∩
            Finset.univ.filter (fun s : α n => π n s ∈ xvEvent rt v q)) then
        xAssignExtend rt Dstar (hDstar.trans hDI) v (gstar n) (Classical.choose hq)
      else
        fun _ _ => LeafRootedTree.defaultU (S.B n) (S.hnAt n)
  have hDplus_inf : ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε' ≤ (μ n).prob (A n ∩ Finset.univ.filter
        (fun s : α n => π n s ∈
          xAssignEvent rt Dplus (hDplus.trans hDI) (gplus n))) := by
    intro n0
    obtain ⟨n, hn, q, hqprob⟩ := h n0
    refine ⟨n, hn, ?_⟩
    have hex : ∃ q : (↥rt.R → S.W n) → S.W n,
        ε' < (μ n).prob (A n ∩ Finset.univ.filter
          (fun s : α n => π n s ∈
            xAssignEvent rt Dstar (hDstar.trans hDI) (gstar n)) ∩
          Finset.univ.filter (fun s : α n => π n s ∈ xvEvent rt v q)) := ⟨q, hqprob⟩
    have hgplus : gplus n =
        xAssignExtend rt Dstar (hDstar.trans hDI) v (gstar n) (Classical.choose hex) := by
      dsimp only [gplus]
      rw [dif_pos hex]
    have hEvent : Finset.univ.filter
        (fun s : α n => π n s ∈
          xAssignEvent rt Dplus (hDplus.trans hDI) (gplus n)) =
        Finset.univ.filter
          (fun s : α n => π n s ∈
            xAssignEvent rt Dstar (hDstar.trans hDI) (gstar n)) ∩
        Finset.univ.filter
          (fun s : α n => π n s ∈ xvEvent rt v (Classical.choose hex)) := by
      rw [hgplus]
      ext s
      rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
      rw [xAssignEvent_extend rt Dstar (hDstar.trans hDI) v hvnot
        (gstar n) (Classical.choose hex)]
      simp only [Finset.mem_univ, true_and, Finset.mem_inter]
    rw [hEvent, ← Finset.inter_assoc]
    exact le_of_lt (Classical.choose_spec hex)
  have hcard := hmax Dplus hDplus gplus ε' hε' hDplus_inf
  have hdisj : Disjoint Dstar ({v.1} : Finset V) := by
    rw [Finset.disjoint_singleton_right]
    exact hvnot
  have hcardplus : Dplus.card = Dstar.card + 1 := by
    dsimp only [Dplus]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

lemma exists_subsequence_maximal_unselected_for_in {rt : LeafRootedTree V}
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    {α : ℕ → Type v} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
    (π : ∀ n, α n → rt.Sample (S.W n))
    (μ : ∀ n, FinProb (α n))
    (A : ∀ n, Finset (α n))
    (D : Finset V) (hDI : D ⊆ rt.I)
    (hA : ∃ ε : ℝ, 0 < ε ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ε ≤ (μ n).prob (A n)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤ (μ (f j)).prob (A (f j) ∩ Finset.univ.filter
          (fun s : α (f j) =>
            π (f j) s ∈ xAssignEvent rt Dstar (hDstar.trans hDI) (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (μ (f j)).prob (A (f j) ∩ Finset.univ.filter
                (fun s : α (f j) =>
                  π (f j) s ∈ xAssignEvent rt Dstar (hDstar.trans hDI) (gstar j)) ∩
                Finset.univ.filter
                  (fun s : α (f j) => π (f j) s ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  obtain ⟨Dstar, hDstar, gstar0, ε, hε, hinf, hmax⟩ :=
    exists_maximal_admissible_for_in S π μ A D hDI hA
  obtain ⟨f, hf, hle, hbound⟩ := exists_subsequence_of_forall_often hinf
  refine ⟨f, hf, hle, Dstar, hDstar, fun j => gstar0 (f j), ε, hε, hbound, ?_⟩
  intro v hvD hvnot ε' hε'
  obtain ⟨n0, hn0⟩ := maximal_admissible_unselected_for_in S π μ A hDI hDstar gstar0
    ε hε hinf hmax v hvD hvnot ε' hε'
  refine ⟨n0, ?_⟩
  intro j hj
  have hfj : n0 ≤ f j := le_trans hj (hle j)
  exact hn0 (f j) hfj

end LeafCondition
