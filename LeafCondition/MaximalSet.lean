import LeafCondition.PhaseUpdate

/-!
# Maximal predictor sets for the initial phase

This file formalizes the finite maximal-set argument behind Lemma 4.1 in the
single-host form: among the subsets `D' ⊆ I` for which some predictor
`g : (R → U) → (D' → U)` has positive joint probability with the acceptance
event, a set of maximal cardinality is chosen.  Then no coordinate outside it
can be predicted with positive probability.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The event that the inner assignment on `D'` equals `g` of the root record
`W`. -/
noncomputable def xAssignEvent (rt : LeafRootedTree V) (D' : Finset V)
    (hDI' : D' ⊆ rt.I) (g : (↥rt.R → U) → (↥D' → U)) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    (fun d : ↥D' => ω.1 ⟨d.1, hDI' d.2⟩) = g ω.2)

/-- The event that the inner assignment at `v` equals `q` of the root record. -/
noncomputable def xvEvent (rt : LeafRootedTree V) (v : ↥rt.I)
    (q : (↥rt.R → U) → U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = q ω.2)

/-- Extend a predictor on `Dstar` to `Dstar ∪ {v}` by `q`. -/
noncomputable def xAssignExtend (rt : LeafRootedTree V) (Dstar : Finset V)
    (hDstar : Dstar ⊆ rt.I) (v : ↥rt.I)
    (gstar : (↥rt.R → U) → (↥Dstar → U)) (q : (↥rt.R → U) → U) :
    (↥rt.R → U) → (↥(Dstar ∪ {v.1}) → U) :=
  fun W d => if h : d.1 ∈ Dstar then gstar W ⟨d.1, h⟩ else q W

lemma xAssignEvent_extend (rt : LeafRootedTree V) (Dstar : Finset V)
    (hDstar : Dstar ⊆ rt.I) (v : ↥rt.I) (hvnot : v.1 ∉ Dstar)
    (gstar : (↥rt.R → U) → (↥Dstar → U)) (q : (↥rt.R → U) → U) :
    xAssignEvent rt (Dstar ∪ {v.1})
        (Finset.union_subset hDstar (Finset.singleton_subset_iff.mpr v.2))
        (xAssignExtend rt Dstar hDstar v gstar q)
      = xAssignEvent rt Dstar hDstar gstar ∩ xvEvent rt v q := by
  classical
  ext ω
  constructor
  · intro hω
    unfold xAssignEvent at hω
    rw [Finset.mem_filter] at hω
    have hω' := hω.2
    rw [Finset.mem_inter]
    constructor
    · unfold xAssignEvent
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext d
      have hmem : d.1 ∈ Dstar ∪ {v.1} := Finset.mem_union_left _ d.2
      have hg : xAssignExtend rt Dstar hDstar v gstar q ω.2 ⟨d.1, hmem⟩ =
          gstar ω.2 d := by
        dsimp only [xAssignExtend]
        rw [dif_pos d.2]
      have hcon := congrFun hω' ⟨d.1, hmem⟩
      rw [hg] at hcon
      have hidx : (⟨d.1, hDstar d.2⟩ : ↥rt.I) =
          ⟨d.1, Finset.union_subset hDstar (Finset.singleton_subset_iff.mpr v.2) hmem⟩ :=
        Subtype.ext rfl
      rw [hidx]
      exact hcon
    · unfold xvEvent
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmem : v.1 ∈ Dstar ∪ {v.1} :=
        Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hg : xAssignExtend rt Dstar hDstar v gstar q ω.2 ⟨v.1, hmem⟩ = q ω.2 := by
        dsimp only [xAssignExtend]
        rw [dif_neg hvnot]
      have hcon := congrFun hω' ⟨v.1, hmem⟩
      rw [hg] at hcon
      have hidx : v =
          (⟨v.1, Finset.union_subset hDstar
            (Finset.singleton_subset_iff.mpr v.2) hmem⟩ : ↥rt.I) := Subtype.ext rfl
      rw [hidx]
      exact hcon
  · intro hω
    rw [Finset.mem_inter] at hω
    obtain ⟨hDs, hxv⟩ := hω
    unfold xAssignEvent at hDs
    rw [Finset.mem_filter] at hDs
    unfold xvEvent at hxv
    rw [Finset.mem_filter] at hxv
    unfold xAssignEvent
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    funext d
    by_cases hd : d.1 ∈ Dstar
    · have hg : xAssignExtend rt Dstar hDstar v gstar q ω.2 d =
          gstar ω.2 ⟨d.1, hd⟩ := by
        dsimp only [xAssignExtend]
        rw [dif_pos hd]
      have hcon := congrFun hDs.2 ⟨d.1, hd⟩
      rw [hg, ← hcon]
    · have hdplus : d.1 = v.1 := by
        have hm := d.2
        rw [Finset.mem_union] at hm
        rcases hm with h | h
        · exact (hd h).elim
        · exact Finset.mem_singleton.mp h
      have hg : xAssignExtend rt Dstar hDstar v gstar q ω.2 d = q ω.2 := by
        dsimp only [xAssignExtend]
        rw [dif_neg hd]
      rw [hg, ← hxv.2]
      exact congrArg (fun x : ↥rt.I => ω.1 x) (Subtype.ext hdplus)

lemma xAssignEvent_empty (rt : LeafRootedTree V) {U : Type*} [Fintype U]
    [DecidableEq U] (g : (↥rt.R → U) → (↥(∅ : Finset V) → U)) :
    xAssignEvent rt (∅ : Finset V) (Finset.empty_subset rt.I) g = Finset.univ := by
  classical
  ext ω
  unfold xAssignEvent
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro _
    trivial
  · intro _
    funext d
    exact (Finset.notMem_empty d.1 d.2).elim

/-- Lemma 4.1 in the single-host form: there is a maximal predictor set with
the unselected condition at every vertex outside it. -/
lemma exists_maximal_unselected
    (rt : LeafRootedTree V) (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (hA : 0 < (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
      (rt.initialAcceptanceEvent B)) :
    ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
      (gstar : (↥rt.R → U) → (↥Dstar → U)),
      0 < (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
          (rt.initialAcceptanceEvent B ∩
            xAssignEvent rt Dstar hDstar gstar) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar →
          ∀ q : (↥rt.R → U) → U,
            (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
              (rt.initialAcceptanceEvent B ∩
                xAssignEvent rt Dstar hDstar gstar ∩
                xvEvent rt v q) = 0 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let A := rt.initialAcceptanceEvent B
  let Fam : Finset (Finset V) :=
    rt.I.powerset.filter (fun D' =>
      ∃ (hDI' : D' ⊆ rt.I) (g : (↥rt.R → U) → (↥D' → U)),
        0 < p.prob (A ∩ xAssignEvent rt D' hDI' g))
  have hFam_nonempty : Fam.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset rt.I), ?_⟩
    have hg : ∀ (W : ↥rt.R → U) (d : ↥(∅ : Finset V)),
        False := fun _ d => Finset.notMem_empty d.1 d.2
    refine ⟨Finset.empty_subset rt.I, fun W d => (hg W d).elim, ?_⟩
    have hx : xAssignEvent rt (D' := ∅) (hDI' := Finset.empty_subset rt.I)
        (g := fun W d => (hg W d).elim) = Finset.univ := by
      ext ω
      unfold xAssignEvent
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro _
        trivial
      · intro _
        funext d
        exact (hg ω.2 d).elim
    rw [hx, Finset.inter_univ]
    exact hA
  obtain ⟨Dstar, hDstar_mem, hmax⟩ :=
    Finset.exists_max_image Fam (fun D' => D'.card) hFam_nonempty
  rw [Finset.mem_filter] at hDstar_mem
  obtain ⟨hDstar_sub_mem, hExists⟩ := hDstar_mem
  have hDstar : Dstar ⊆ rt.I := Finset.mem_powerset.mp hDstar_sub_mem
  obtain ⟨hDstar', gstar, hgstar_pos⟩ := hExists
  refine ⟨Dstar, hDstar', gstar, hgstar_pos, ?_⟩
  intro v hvnot q
  by_contra hnot
  have hpos : 0 < p.prob (A ∩ xAssignEvent rt Dstar hDstar' gstar ∩
      xvEvent rt v q) := by
    rcases lt_or_eq_of_le (p.prob_nonneg _) with hlt | heq
    · exact hlt
    · exact (hnot heq.symm).elim
  let Dplus : Finset V := Dstar ∪ {v.1}
  have hDplus_sub : Dplus ⊆ rt.I := by
    refine Finset.union_subset hDstar' ?_
    exact Finset.singleton_subset_iff.mpr v.2
  let gplus : (↥rt.R → U) → (↥Dplus → U) :=
    fun W d => if h : d.1 ∈ Dstar then gstar W ⟨d.1, h⟩ else q W
  have hx_eq : xAssignEvent rt (D' := Dplus) (hDI' := hDplus_sub) (g := gplus)
      = (xAssignEvent rt Dstar hDstar' gstar) ∩ (xvEvent rt v q) := by
    ext ω
    constructor
    · intro hω
      unfold xAssignEvent at hω
      rw [Finset.mem_filter] at hω
      have hω' := hω.2
      rw [Finset.mem_inter]
      constructor
      · unfold xAssignEvent
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext d
        have hmem : d.1 ∈ Dplus := Finset.mem_union_left _ d.2
        have hg : gplus ω.2 ⟨d.1, hmem⟩ = gstar ω.2 d := by
          simp only [gplus]
          rw [dif_pos d.2]
        have hcon := congrFun hω' ⟨d.1, hmem⟩
        rw [hg] at hcon
        have hidx : (⟨d.1, hDstar' d.2⟩ : ↥rt.I) =
            ⟨d.1, hDplus_sub hmem⟩ := Subtype.ext rfl
        rw [hidx]
        exact hcon
      · unfold xvEvent
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmem : v.1 ∈ Dplus := Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have hg : gplus ω.2 ⟨v.1, hmem⟩ = q ω.2 := by
          simp only [gplus]
          rw [dif_neg hvnot]
        have hcon := congrFun hω' ⟨v.1, hmem⟩
        rw [hg] at hcon
        have hidx : v = (⟨v.1, hDplus_sub hmem⟩ : ↥rt.I) := Subtype.ext rfl
        rw [hidx]
        exact hcon
    · intro hω
      rw [Finset.mem_inter] at hω
      obtain ⟨hDs, hxv⟩ := hω
      unfold xAssignEvent at hDs
      rw [Finset.mem_filter] at hDs
      unfold xvEvent at hxv
      rw [Finset.mem_filter] at hxv
      unfold xAssignEvent
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext d
      by_cases hd : d.1 ∈ Dstar
      · have hg : gplus ω.2 d = gstar ω.2 ⟨d.1, hd⟩ := by
          simp only [gplus]
          rw [dif_pos hd]
        have hcon := congrFun hDs.2 ⟨d.1, hd⟩
        rw [hg, ← hcon]
      · have hdplus : d.1 = v.1 := by
          have hm := d.2
          rw [Finset.mem_union] at hm
          rcases hm with h | h
          · exact (hd h).elim
          · exact Finset.mem_singleton.mp h
        have hg : gplus ω.2 d = q ω.2 := by
          simp only [gplus]
          rw [dif_neg hd]
        rw [hg, ← hxv.2]
        exact congrArg (fun x : ↥rt.I => ω.1 x) (Subtype.ext hdplus)
  have hDplus_mem : Dplus ∈ Fam := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr hDplus_sub, hDplus_sub, gplus, ?_⟩
    have hset : A ∩ xAssignEvent rt (D' := Dplus) (hDI' := hDplus_sub) (g := gplus)
        = A ∩ xAssignEvent rt Dstar hDstar' gstar ∩ xvEvent rt v q := by
      rw [hx_eq, ← Finset.inter_assoc]
    rw [hset]
    exact hpos
  have hcard : Dplus.card = Dstar.card + 1 := by
    have hdisj : Disjoint Dstar ({v.1} : Finset V) := by
      rw [Finset.disjoint_singleton_right]
      exact hvnot
    dsimp only [Dplus]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have := hmax Dplus hDplus_mem
  omega

end LeafCondition
