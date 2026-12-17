import LeafCondition.PhaseInitialLaw
import LeafCondition.PhaseInjectivity
import LeafCondition.TerminalPhase
import Mathlib

/-!
# Updating the local phase

This file begins the formalisation of Lemma 3.11 (kernel update).  The first
ingredients are the ordinary root kernel of a component and the fact that the
only component of `T[I]` is `I` itself.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma components_empty_eq : rt.components ∅ = {rt.I} := by
  classical
  ext J
  constructor
  · intro hJ
    rw [Finset.mem_singleton]
    obtain ⟨v, hvJ⟩ := rt.component_nonempty hJ
    have hvI : v ∈ rt.I :=
      (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hJ hvJ)).1
    exact rt.component_eq_of_mem_inter hJ rt.I_mem_components_empty hvJ hvI
  · intro hJ
    rw [Finset.mem_singleton] at hJ
    subst hJ
    exact rt.I_mem_components_empty

/-- The ordinary root kernel of a component `J`: conditional on the images on
`J`, its roots are independent uniform neighbours of their parents. -/
noncomputable def ordinaryRootKernel (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) :
    (J : Finset V) → RootKernel (U := U) rt J :=
  fun J xJ =>
    FinProb.pi (fun r : ↥(rt.Rset J) =>
      let r0 : ↥rt.R := ⟨r.1, rt.Rset_subset_R J r.2⟩
      let hparent : (rt.rootParent r0).1 ∈ J :=
        rt.rootParent_mem_of_mem_Rset (D := J) (r := r0) r.2
      LeafCondition.hostStep B hpos
        (xJ ⟨(rt.rootParent r0).1, hparent⟩))

lemma rootLaw_empty_ordinary_mass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.rootLaw B hpos ∅ (rt.ordinaryRootKernel B hpos) x).mass w =
      ∏ r : ↥rt.R,
        (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r) := by
  classical
  rw [rt.rootLaw_mass]
  rw [Fintype.prod_sum_type]
  haveI : IsEmpty ↥(rt.Rset ∅) :=
    (Finset.isEmpty_coe_sort).mpr rt.Rset_empty
  have hRprod : (∏ a₂ : ↥(rt.Rset ∅),
      (rt.blockDist B hpos ∅ (rt.ordinaryRootKernel B hpos) x (Sum.inr a₂)).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex ∅)
          (rt.exists_unique_rootBlock ∅)) w (Sum.inr a₂))) = 1 :=
    Fintype.prod_empty (fun a₂ : ↥(rt.Rset ∅) =>
      (rt.blockDist B hpos ∅ (rt.ordinaryRootKernel B hpos) x (Sum.inr a₂)).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex ∅)
          (rt.exists_unique_rootBlock ∅)) w (Sum.inr a₂)))
  rw [hRprod, mul_one]
  haveI hcompUnique : Unique ↥(rt.components ∅) :=
    { default := ⟨rt.I, rt.I_mem_components_empty⟩
      uniq := fun J => by
        apply Subtype.ext
        have hmem : J.1 ∈ ({rt.I} : Finset (Finset V)) := by
          rw [← rt.components_empty_eq]
          exact J.2
        exact Finset.mem_singleton.mp hmem }
  rw [Fintype.prod_unique]
  have hdef : (default : ↥(rt.components ∅)) =
      ⟨rt.I, rt.I_mem_components_empty⟩ :=
    (Unique.uniq (self := hcompUnique)
      ⟨rt.I, rt.I_mem_components_empty⟩).symm
  rw [hdef]
  have hblock := rt.blockEquiv_inl_eq_rootBlockFunEquiv_restrictW (D := ∅)
    (Uset := rt.I) rt.I_mem_components_empty w
  rw [show rt.blockDist B hpos ∅ (rt.ordinaryRootKernel B hpos) x
        (Sum.inl (⟨rt.I, rt.I_mem_components_empty⟩ :
          ↥(rt.components ∅))) =
      ((rt.ordinaryRootKernel B hpos rt.I
        (fun v : ↥rt.I => x ⟨v.1,
          rt.component_subset_I rt.I_mem_components_empty v.2⟩)).map
        (rt.rootBlockFunEquiv (U := U) rt.I).toFun) from rfl]
  rw [hblock]
  rw [Equiv.toFun_as_coe]
  rw [FinProb.map_equiv_mass]
  rw [Equiv.symm_apply_apply]
  have hxJ : (fun v : ↥rt.I => x ⟨v.1,
      rt.component_subset_I rt.I_mem_components_empty v.2⟩) = x := by
    funext v
    rfl
  rw [hxJ]
  rw [show rt.ordinaryRootKernel B hpos rt.I x =
      FinProb.pi (fun r : ↥(rt.Rset rt.I) =>
        LeafCondition.hostStep B hpos
          (x ⟨(rt.rootParent ⟨r.1, rt.Rset_subset_R rt.I r.2⟩).1,
            rt.rootParent_mem_of_mem_Rset (D := rt.I)
              (r := ⟨r.1, rt.Rset_subset_R rt.I r.2⟩) r.2⟩)) from rfl]
  rw [FinProb.pi_apply]
  let e : ↥(rt.Rset rt.I) ≃ ↥rt.R :=
    { toFun := fun r => ⟨r.1, by rw [← rt.Rset_I_eq]; exact r.2⟩
      invFun := fun r => ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩
      left_inv := by intro r; exact Subtype.ext rfl
      right_inv := by intro r; exact Subtype.ext rfl }
  refine Fintype.prod_equiv e
    (fun r : ↥(rt.Rset rt.I) =>
      (LeafCondition.hostStep B hpos
        (x ⟨(rt.rootParent ⟨r.1, rt.Rset_subset_R rt.I r.2⟩).1,
          rt.rootParent_mem_of_mem_Rset (D := rt.I)
            (r := ⟨r.1, rt.Rset_subset_R rt.I r.2⟩) r.2⟩)).mass
        ((rt.restrictW w rt.I) r))
    (fun r : ↥rt.R =>
      (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r)) ?_
  intro r
  rfl

lemma innerPhaseLaw_empty_ordinary_mass_eq_initial (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (ω : rt.Sample U) :
    (rt.innerPhaseLaw B hpos hE ∅ (rt.ordinaryRootKernel B hpos)).mass ω =
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).mass ω := by
  classical
  rcases ω with ⟨x, w⟩
  change (rt.phaseLaw B hpos ∅ (rt.ordinaryRootKernel B hpos)
      (rt.innerLaw B hpos hE)).mass (x, w) =
    (rt.phaseLaw B hpos rt.I (rt.initialKernel B hn)
      (rt.innerLaw B hpos hE)).mass (x, w)
  rw [rt.phaseLaw_mass, rt.phaseLaw_mass]
  rw [rt.rootLaw_empty_ordinary_mass B hpos x w,
    rt.rootLaw_I_mass B hpos (rt.initialKernel B hn) x w]

lemma innerPhaseLaw_empty_ordinary_eq_initial (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) :
    rt.innerPhaseLaw B hpos hE ∅ (rt.ordinaryRootKernel B hpos) =
      rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn) := by
  apply FinProb.ext_mass
  funext ω
  exact rt.innerPhaseLaw_empty_ordinary_mass_eq_initial B hpos hE hn ω

noncomputable def initialAcceptanceEvent (B : BipartiteHost U) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω => IsGood rt.G rt.colour B ∅ (rt.fullMap ω))

lemma mem_initialAcceptanceEvent (B : BipartiteHost U) (ω : rt.Sample U) :
    ω ∈ rt.initialAcceptanceEvent B ↔
      IsGood rt.G rt.colour B ∅ (rt.fullMap ω) := by
  have hdef : rt.initialAcceptanceEvent B =
      (Finset.univ : Finset (rt.Sample U)).filter
        (fun ω => IsGood rt.G rt.colour B ∅ (rt.fullMap ω)) := rfl
  rw [hdef, Finset.mem_filter]
  simp

lemma treeHomLaw_prob_good_empty_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J) :
    (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B hpos hE).prob
        (Finset.univ.filter (fun f : V → U => IsGood rt.G rt.colour B ∅ f)) =
      (rt.innerPhaseLaw B hpos hE rt.I K).prob
        (rt.initialAcceptanceEvent B) := by
  classical
  rw [← rt.innerPhaseLaw_I_eq_treeHomLaw_map B hpos hE K]
  rw [FinProb.prob_map]
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change IsGood rt.G rt.colour B ∅ (rt.fullMap ω) ↔
    ω ∈ rt.initialAcceptanceEvent B
  exact (rt.mem_initialAcceptanceEvent B ω).symm

lemma initialAcceptanceEvent_prob_ge (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ) :
    1 - 2 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 / B.avgDegree ≤
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (rt.initialAcceptanceEvent B) := by
  classical
  have hcardpos : 1 ≤ Fintype.card V := by
    obtain ⟨u, _hu⟩ := rt.I_nonempty
    exact Fintype.card_pos_iff.mpr ⟨u⟩
  have hgood := treeHomLaw_good_prob U (Fintype.card V) hcardpos V rt.G
    rt.isTree rfl rt.colour rt.colour_proper B hpos hE hNr hn hκ1
    (∅ : Finset U)
  rw [← rt.treeHomLaw_prob_good_empty_eq B hpos hE
    (rt.initialKernel B hn)]
  simpa using hgood

lemma localVertex_injective {J : Finset V} (hJ : J ⊆ rt.I)
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    Function.Injective (rt.localVertex xJ wJ xB) := by
  classical
  intro z1 z2 h
  rcases z1 with v1 | (r1 | b1) <;> rcases z2 with v2 | (r2 | b2)
  · change v1.1 = v2.1 at h
    exact congrArg Sum.inl (Subtype.ext h)
  · change v1.1 = r2.1 at h
    exfalso
    have hvI : v1.1 ∈ rt.I := hJ v1.2
    have hrR : r2.1 ∈ rt.R := rt.Rset_subset_R J r2.2
    exact (rt.mem_I.mp (h ▸ hvI)) hrR
  · change v1.1 = b2.1 at h
    exfalso
    have hbnotJ : b2.1 ∉ J := (rt.mem_Bset.mp b2.2).2.1
    exact hbnotJ (h ▸ v1.2)
  · change r1.1 = v2.1 at h
    exfalso
    have hrR : r1.1 ∈ rt.R := rt.Rset_subset_R J r1.2
    have hvI : v2.1 ∈ rt.I := hJ v2.2
    exact (rt.mem_I.mp (h ▸ hvI)) hrR
  · change r1.1 = r2.1 at h
    exact congrArg (fun r => Sum.inr (Sum.inl r)) (Subtype.ext h)
  · change r1.1 = b2.1 at h
    exfalso
    have hrR : r1.1 ∈ rt.R := rt.Rset_subset_R J r1.2
    have hbI : b2.1 ∈ rt.I := rt.Bset_subset_I J b2.2
    exact (rt.mem_I.mp (h ▸ hbI)) hrR
  · change b1.1 = v2.1 at h
    exfalso
    have hbnotJ : b1.1 ∉ J := (rt.mem_Bset.mp b1.2).2.1
    have hvJ : v2.1 ∈ J := v2.2
    exact hbnotJ (h ▸ hvJ)
  · change b1.1 = r2.1 at h
    exfalso
    have hbI : b1.1 ∈ rt.I := rt.Bset_subset_I J b1.2
    have hrR : r2.1 ∈ rt.R := rt.Rset_subset_R J r2.2
    exact (rt.mem_I.mp hbI) (h ▸ hrR)
  · change b1.1 = b2.1 at h
    exact congrArg (fun b => Sum.inr (Sum.inr b)) (Subtype.ext h)

lemma localFun_eq_fullMap {J : Finset V} (hJ : J ⊆ rt.I) (ω : rt.Sample U)
    (z : ↥J ⊕ (↥(rt.Rset J) ⊕ ↥(rt.Bset J))) :
    rt.localFun (fun v : ↥J => ω.1 ⟨v.1, hJ v.2⟩)
        (rt.localW J ω) (rt.localB J ω) z =
      rt.fullMap ω
        (rt.localVertex (fun v : ↥J => ω.1 ⟨v.1, hJ v.2⟩)
          (rt.localW J ω) (rt.localB J ω) z) := by
  classical
  rcases z with v | (r | b)
  · change (fun v : ↥J => ω.1 ⟨v.1, hJ v.2⟩) v = rt.fullMap ω v.1
    rw [rt.fullMap_inner (u := ⟨v.1, hJ v.2⟩) ω]
  · change rt.localW J ω r = rt.fullMap ω r.1
    rw [rt.fullMap_root (r := ⟨r.1, rt.Rset_subset_R J r.2⟩) ω]
    change rt.restrictW ω.2 J r =
      ω.2 ⟨r.1, rt.Rset_subset_R J r.2⟩
    rfl
  · change rt.localB J ω b = rt.fullMap ω b.1
    rw [rt.fullMap_inner (u := ⟨b.1, rt.Bset_subset_I J b.2⟩) ω]
    change rt.restrictB ω.1 J b =
      ω.1 ⟨b.1, rt.Bset_subset_I J b.2⟩
    rfl

lemma isLocalEmbedding_of_isGood {J : Finset V} (hJ : J ⊆ rt.I)
    (ω : rt.Sample U) (hGood : IsGood rt.G rt.colour B ∅ (rt.fullMap ω)) :
    rt.IsLocalEmbedding B (fun v : ↥J => ω.1 ⟨v.1, hJ v.2⟩)
      (rt.localW J ω) (rt.localB J ω) := by
  classical
  let xJ : ↥J → U := fun v => ω.1 ⟨v.1, hJ v.2⟩
  let wJ := rt.localW J ω
  let xB := rt.localB J ω
  change rt.IsLocalEmbedding B xJ wJ xB
  refine ⟨?_, ?_, ?_⟩
  · intro z1 z2 h
    apply rt.localVertex_injective hJ (xJ := xJ) (wJ := wJ) (xB := xB)
    apply hGood.2.1
    rw [← rt.localFun_eq_fullMap hJ ω z1,
      ← rt.localFun_eq_fullMap hJ ω z2]
    exact h
  · intro u v huv
    rw [rt.localFun_eq_fullMap hJ ω u, rt.localFun_eq_fullMap hJ ω v]
    exact hGood.1.2 huv
  · intro u
    rw [rt.localFun_eq_fullMap hJ ω u]
    exact hGood.1.1 _

/-- A global embedding restricts to a local embedding on any induced
subtree. -/
lemma IsGlobalEmbedding.isLocalEmbedding {B : BipartiteHost U} {ω : rt.Sample U}
    (h : rt.IsGlobalEmbedding B ω) {J : Finset V} (hJ : J ⊆ rt.I) :
    rt.IsLocalEmbedding B (fun v : ↥J => ω.1 ⟨v.1, hJ v.2⟩)
      (rt.localW J ω) (rt.localB J ω) :=
  rt.isLocalEmbedding_of_isGood hJ ω ⟨h.1, h.2, fun w => by simp⟩

lemma localEvent_I_eq_eventW (w : ↥(rt.Rset rt.I) → U)
    (xB : ↥(rt.Bset rt.I) → U) :
    rt.localEvent (D := ∅) rt.I_mem_components_empty w xB =
      rt.eventW ∅ rt.I_mem_components_empty w := by
  classical
  haveI : IsEmpty ↥(rt.Bset rt.I) :=
    (Finset.isEmpty_coe_sort).mpr rt.Bset_I_eq_empty
  rw [rt.eventW_eq_localW]
  ext ω
  change ω ∈ (Finset.univ : Finset (rt.Sample U)).filter
      (fun ω => rt.localW rt.I ω = w ∧ rt.localB rt.I ω = xB) ↔
    ω ∈ (Finset.univ : Finset (rt.Sample U)).filter
      (fun ω => rt.localW rt.I ω = w)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    funext b
    exact (IsEmpty.false b).elim

noncomputable def terminalLaw (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G) :
    FinProb (rt.Sample U) :=
  rt.innerPhaseLaw B hpos hE ∅ (rt.ordinaryRootKernel B hpos)

noncomputable def condAtom (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (H : Finset (rt.Sample U)) (v : ↥rt.I) (a : U)
    (w : ↥(rt.Rset rt.I) → U) : ℝ :=
  condProb (rt.terminalLaw B hpos hE)
    (rt.eventW ∅ rt.I_mem_components_empty w) (H ∩ rt.eventXu v a)

lemma exists_argmaxCond (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (v : ↥rt.I)
    (w : ↥(rt.Rset rt.I) → U) :
  ∃ a0 : U, ∀ a : U,
    rt.condAtom B hpos hE H v a w ≤
      rt.condAtom B hpos hE H v a0 w := by
  classical
  letI : Nonempty U := ⟨defaultU B hn⟩
  obtain ⟨a0, _ha0, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset U)
    (fun a : U => rt.condAtom B hpos hE H v a w) Finset.univ_nonempty
  exact ⟨a0, fun a => hmax a (Finset.mem_univ a)⟩

noncomputable def argmaxCond (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (v : ↥rt.I)
    (w : ↥(rt.Rset rt.I) → U) : U :=
  (rt.exists_argmaxCond B hpos hE hn H v w).choose

noncomputable def condAtomMaxSum (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U))
    (w : ↥(rt.Rset rt.I) → U) : ℝ :=
  ∑ v : ↥rt.I,
    rt.condAtom B hpos hE H v
      (rt.argmaxCond B hpos hE hn H v w) w

noncomputable def terminalPhaseWeight (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ) :
    (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ :=
  fun J xJ wJ xB =>
    if hJ : J = rt.I then
      let xI : ↥rt.I → U := hJ ▸ xJ
      let wI : ↥(rt.Rset rt.I) → U := hJ ▸ wJ
      let wR : ↥rt.R → U := fun r =>
        wI ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩
      if (xI, wR) ∈ H ∧
          rt.condAtomMaxSum B hpos hE hn H wI ≤ δ then 1 else 0
    else 0

lemma terminalPhaseWeight_apply_I (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ)
    (xI : ↥rt.I → U) (wI : ↥(rt.Rset rt.I) → U)
    (xB : ↥(rt.Bset rt.I) → U) :
    rt.terminalPhaseWeight B hpos hE hn H δ rt.I xI wI xB =
      if (xI, fun r : ↥rt.R =>
            wI ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩) ∈ H ∧
          rt.condAtomMaxSum B hpos hE hn H wI ≤ δ then 1 else 0 := by
  have hstep : rt.terminalPhaseWeight B hpos hE hn H δ rt.I xI wI xB =
      (if hJ : rt.I = rt.I then
        let xI' : ↥rt.I → U := hJ ▸ xI
        let wI' : ↥(rt.Rset rt.I) → U := hJ ▸ wI
        let wR : ↥rt.R → U := fun r =>
          wI' ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩
        if (xI', wR) ∈ H ∧
            rt.condAtomMaxSum B hpos hE hn H wI' ≤ δ then 1 else 0
      else 0) := rfl
  rw [hstep, dif_pos rfl]

lemma localW_I_wR (xI : ↥rt.I → U) (wI : ↥(rt.Rset rt.I) → U) :
    rt.localW rt.I (xI, fun r : ↥rt.R =>
      wI ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩) = wI := by
  funext r
  change wI ⟨r.1, r.2⟩ = wI r
  rfl

lemma terminalPhaseWeight_support (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ)
    (hH_sub : H ⊆ rt.initialAcceptanceEvent B) :
    rt.phaseSupport B ∅ (rt.terminalPhaseWeight B hpos hE hn H δ) := by
  classical
  intro J hJ xJ wJ xB
  have hJeq : J = rt.I := by
    have hmem : J ∈ ({rt.I} : Finset (Finset V)) := by
      rw [← rt.components_empty_eq]
      exact hJ
    exact Finset.mem_singleton.mp hmem
  subst hJeq
  rw [rt.terminalPhaseWeight_apply_I]
  split_ifs with h
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro _hpos
    have hloc := rt.isLocalEmbedding_of_isGood (J := rt.I)
      (Finset.Subset.refl rt.I)
      (ω := (xJ, fun r : ↥rt.R =>
        wJ ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩))
      ((rt.mem_initialAcceptanceEvent B _).mp (hH_sub h.1))
    have hx : (fun v : ↥rt.I =>
        xJ ⟨v.1, (Finset.Subset.refl rt.I) v.2⟩) = xJ := by
      funext v
      rfl
    have hw : rt.localW rt.I (xJ, fun r : ↥rt.R =>
        wJ ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩) = wJ := by
      exact rt.localW_I_wR xJ wJ
    have hB : rt.localB rt.I (xJ, fun r : ↥rt.R =>
        wJ ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩) = xB := by
      haveI : IsEmpty ↥(rt.Bset rt.I) :=
        (Finset.isEmpty_coe_sort).mpr rt.Bset_I_eq_empty
      funext b
      exact (IsEmpty.false b).elim
    rw [hx, hw, hB] at hloc
    exact hloc
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro h0
    norm_num at h0

lemma terminalPhaseWeight_on_eventW (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U) :
    ∀ ω ∈ rt.eventW ∅ rt.I_mem_components_empty w,
      rt.terminalPhaseWeight B hpos hE hn H δ rt.I
          (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω) =
        if ω ∈ H ∧
            rt.condAtomMaxSum B hpos hE hn H w ≤ δ then 1 else 0 := by
  classical
  intro ω hω
  have hlocalW : rt.localW rt.I ω = w := by
    rw [rt.eventW_eq_localW] at hω
    exact (Finset.mem_filter.mp hω).2
  have hwR : rt.extendW w = ω.2 := by
    rw [← hlocalW]
    exact rt.extendW_restrictW ω.2
  rw [rt.localX_I ω, hlocalW]
  rw [rt.terminalPhaseWeight_apply_I B hpos hE hn H δ ω.1 w
    (rt.localB rt.I ω)]
  change (if (ω.1, rt.extendW w) ∈ H ∧
      rt.condAtomMaxSum B hpos hE hn H w ≤ δ then 1 else 0) = _
  rw [hwR]

lemma mem_eventXu (v : ↥rt.I) (a : U) (ω : rt.Sample U) :
    ω ∈ rt.eventXu v a ↔ ω.1 v = a := by
  change ω ∈ (Finset.univ : Finset (rt.Sample U)).filter
    (fun ω : rt.Sample U => ω.1 v = a) ↔ ω.1 v = a
  simp

lemma mem_eventW_iff (w : ↥(rt.Rset rt.I) → U) (ω : rt.Sample U) :
    ω ∈ rt.eventW ∅ rt.I_mem_components_empty w ↔
      rt.localW rt.I ω = w := by
  rw [rt.eventW_eq_localW]
  simp

lemma localW_eq_of_mem_eventW {w : ↥(rt.Rset rt.I) → U}
    {ω : rt.Sample U}
    (hω : ω ∈ rt.eventW ∅ rt.I_mem_components_empty w) :
    rt.localW rt.I ω = w :=
  (rt.mem_eventW_iff w ω).mp hω

lemma argmaxCond_spec (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (v : ↥rt.I)
    (w : ↥(rt.Rset rt.I) → U) (a : U) :
    rt.condAtom B hpos hE H v a w ≤
      rt.condAtom B hpos hE H v
        (rt.argmaxCond B hpos hE hn H v w) w := by
  classical
  exact (Classical.choose_spec
    (rt.exists_argmaxCond B hpos hE hn H v w)) a

lemma condAtom_le_condAtomMaxSum (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (v : ↥rt.I)
    (w : ↥(rt.Rset rt.I) → U) (a : U) :
    rt.condAtom B hpos hE H v a w ≤
      rt.condAtomMaxSum B hpos hE hn H w := by
  classical
  have h1 := rt.argmaxCond_spec B hpos hE hn H v w a
  have h2 : rt.condAtom B hpos hE H v
      (rt.argmaxCond B hpos hE hn H v w) w ≤
        rt.condAtomMaxSum B hpos hE hn H w := by
    change rt.condAtom B hpos hE H v
        (rt.argmaxCond B hpos hE hn H v w) w ≤
      ∑ u : ↥rt.I, rt.condAtom B hpos hE H u
        (rt.argmaxCond B hpos hE hn H u w) w
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun u : ↥rt.I => rt.condAtom B hpos hE H u
        (rt.argmaxCond B hpos hE hn H u w) w) ?_ (Finset.mem_univ v)
    intro u _
    exact condProb_nonneg _ _ _
  exact h1.trans h2

lemma terminalPhaseWeight_atomBound (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ) (hδ : 0 ≤ δ) :
    rt.phaseAtomBound B hpos hE ∅ (rt.ordinaryRootKernel B hpos)
      (rt.terminalPhaseWeight B hpos hE hn H δ) δ := by
  classical
  intro J hJ wJ xB hprob v a
  have hJeq : J = rt.I := by
    have hmem : J ∈ ({rt.I} : Finset (Finset V)) := by
      rw [← rt.components_empty_eq]
      exact hJ
    exact Finset.mem_singleton.mp hmem
  subst hJeq
  let s : Finset (rt.Sample U) := rt.eventW ∅ rt.I_mem_components_empty wJ
  have hs : rt.localEvent (D := ∅) rt.I_mem_components_empty wJ xB = s :=
    rt.localEvent_I_eq_eventW wJ xB
  let f : rt.Sample U → ℝ := fun ω =>
    rt.terminalPhaseWeight B hpos hE hn H δ rt.I
        (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω) *
      (if rt.localX rt.I_mem_components_empty ω v = a then 1 else 0)
  change (rt.terminalLaw B hpos hE).condExpect
    (rt.localEvent (D := ∅) rt.I_mem_components_empty wJ xB) f ≤ δ
  rw [hs]
  by_cases ht : rt.condAtomMaxSum B hpos hE hn H wJ ≤ δ
  · have hfg : ∀ ω ∈ s,
        f ω = (if ω ∈ H ∩ rt.eventXu v a then 1 else 0) := by
      intro ω hω
      dsimp only [f]
      rw [rt.terminalPhaseWeight_on_eventW B hpos hE hn H δ wJ xB ω hω]
      rw [rt.localX_I ω]
      by_cases hH : ω ∈ H
      · have hcond : ω ∈ H ∧ rt.condAtomMaxSum B hpos hE hn H wJ ≤ δ :=
          ⟨hH, ht⟩
        rw [if_pos hcond]
        by_cases hcol : ω.1 v = a
        · have hmem : ω ∈ H ∩ rt.eventXu v a :=
            Finset.mem_inter.mpr ⟨hH, (rt.mem_eventXu v a ω).mpr hcol⟩
          rw [if_pos hcol, if_pos hmem]
          norm_num
        · have hnot : ω ∉ H ∩ rt.eventXu v a := by
            intro hm
            exact hcol ((rt.mem_eventXu v a ω).mp (Finset.mem_inter.mp hm).2)
          rw [if_neg hcol, if_neg hnot]
          norm_num
      · have hcond : ¬ (ω ∈ H ∧ rt.condAtomMaxSum B hpos hE hn H wJ ≤ δ) :=
          fun hc => hH hc.1
        have hnot : ω ∉ H ∩ rt.eventXu v a := by
          intro hm
          exact hH (Finset.mem_inter.mp hm).1
        rw [if_neg hcond, if_neg hnot]
        norm_num
    have hcongr := condExpect_congr (rt.terminalLaw B hpos hE) s f
      (fun ω : rt.Sample U => if ω ∈ H ∩ rt.eventXu v a then 1 else 0) hfg
    rw [hcongr]
    rw [condExpect_indicator]
    have hbound := rt.condAtom_le_condAtomMaxSum B hpos hE hn H v wJ a
    exact hbound.trans ht
  · have hfg : ∀ ω ∈ s, f ω = 0 := by
      intro ω hω
      dsimp only [f]
      rw [rt.terminalPhaseWeight_on_eventW B hpos hE hn H δ wJ xB ω hω]
      rw [rt.localX_I ω]
      have hcond : ¬ (ω ∈ H ∧ rt.condAtomMaxSum B hpos hE hn H wJ ≤ δ) :=
        fun hc => ht hc.2
      rw [if_neg hcond]
      ring
    have hcongr := condExpect_congr (rt.terminalLaw B hpos hE) s f
      (fun _ : rt.Sample U => (0 : ℝ)) hfg
    rw [hcongr]
    have hzero : (rt.terminalLaw B hpos hE).condExpect s
        (fun _ : rt.Sample U => (0 : ℝ)) = 0 := by
      unfold FinProb.condExpect
      simp
    rw [hzero]
    exact hδ

lemma terminalPhaseWeight_mean_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U) :
    (rt.terminalLaw B hpos hE).condExpect
        (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
        (fun ω => rt.terminalPhaseWeight B hpos hE hn H δ rt.I
          (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω)) =
      if rt.condAtomMaxSum B hpos hE hn H w ≤ δ then
        condProb (rt.terminalLaw B hpos hE)
          (rt.eventW ∅ rt.I_mem_components_empty w) H
      else 0 := by
  classical
  let s : Finset (rt.Sample U) :=
    rt.eventW ∅ rt.I_mem_components_empty w
  have hs : rt.localEvent (D := ∅) rt.I_mem_components_empty w xB = s :=
    rt.localEvent_I_eq_eventW w xB
  rw [hs]
  by_cases ht : rt.condAtomMaxSum B hpos hE hn H w ≤ δ
  · have hfg : ∀ ω ∈ s,
        rt.terminalPhaseWeight B hpos hE hn H δ rt.I
            (rt.localX rt.I_mem_components_empty ω)
            (rt.localW rt.I ω) (rt.localB rt.I ω) =
          (if ω ∈ H then 1 else 0) := by
      intro ω hω
      rw [rt.terminalPhaseWeight_on_eventW B hpos hE hn H δ w xB ω hω]
      by_cases hH : ω ∈ H
      · rw [if_pos ⟨hH, ht⟩, if_pos hH]
      · rw [if_neg (fun hc => hH hc.1), if_neg hH]
    have hcongr := condExpect_congr (rt.terminalLaw B hpos hE) s
      (fun ω => rt.terminalPhaseWeight B hpos hE hn H δ rt.I
        (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω))
      (fun ω : rt.Sample U => if ω ∈ H then 1 else 0) hfg
    rw [hcongr]
    rw [condExpect_indicator]
    rw [if_pos ht]
  · have hfg : ∀ ω ∈ s,
        rt.terminalPhaseWeight B hpos hE hn H δ rt.I
            (rt.localX rt.I_mem_components_empty ω)
            (rt.localW rt.I ω) (rt.localB rt.I ω) = 0 := by
      intro ω hω
      rw [rt.terminalPhaseWeight_on_eventW B hpos hE hn H δ w xB ω hω]
      rw [if_neg (fun hc => ht hc.2)]
    have hcongr := condExpect_congr (rt.terminalLaw B hpos hE) s
      (fun ω => rt.terminalPhaseWeight B hpos hE hn H δ rt.I
        (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω))
      (fun _ : rt.Sample U => (0 : ℝ)) hfg
    rw [hcongr]
    have hzero : (rt.terminalLaw B hpos hE).condExpect s
        (fun _ : rt.Sample U => (0 : ℝ)) = 0 := by
      unfold FinProb.condExpect
      simp
    rw [hzero, if_neg ht]

lemma sum_condAtom_eq_prob (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (v : ↥rt.I) :
    (∑ w : ↥(rt.Rset rt.I) → U,
      (rt.terminalLaw B hpos hE).prob
          (rt.eventW ∅ rt.I_mem_components_empty w) *
        rt.condAtom B hpos hE H v
          (rt.argmaxCond B hpos hE hn H v w) w) =
      (rt.terminalLaw B hpos hE).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = rt.argmaxCond B hpos hE hn H v
            (rt.restrictW ω.2 rt.I))) := by
  classical
  let p := rt.terminalLaw B hpos hE
  let qv : (↥rt.R → U) → U := fun r =>
    rt.argmaxCond B hpos hE hn H v (rt.restrictW r rt.I)
  let E : Finset (rt.Sample U) :=
    H ∩ Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = qv ω.2)
  change (∑ w : ↥(rt.Rset rt.I) → U,
      p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
        rt.condAtom B hpos hE H v
          (rt.argmaxCond B hpos hE hn H v w) w) = p.prob E
  have hterm : ∀ w : ↥(rt.Rset rt.I) → U,
      p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
        rt.condAtom B hpos hE H v
          (rt.argmaxCond B hpos hE hn H v w) w =
      p.prob (rt.eventW ∅ rt.I_mem_components_empty w ∩ H ∩
        rt.eventXu v (rt.argmaxCond B hpos hE hn H v w)) := by
    intro w
    rw [show rt.condAtom B hpos hE H v
        (rt.argmaxCond B hpos hE hn H v w) w =
      condProb p (rt.eventW ∅ rt.I_mem_components_empty w)
        (H ∩ rt.eventXu v (rt.argmaxCond B hpos hE hn H v w)) from rfl]
    rw [← prob_inter_eq_prob_mul_condProb p
      (rt.eventW ∅ rt.I_mem_components_empty w)
      (H ∩ rt.eventXu v (rt.argmaxCond B hpos hE hn H v w))]
    congr 1
    ext ω
    simp only [Finset.mem_inter]
    tauto
  have hset : ∀ w : ↥(rt.Rset rt.I) → U,
      rt.eventW ∅ rt.I_mem_components_empty w ∩ H ∩
        rt.eventXu v (rt.argmaxCond B hpos hE hn H v w) =
      E ∩ rt.eventW ∅ rt.I_mem_components_empty w := by
    intro w
    ext ω
    constructor
    · intro h
      have h1 := Finset.mem_inter.mp h
      have h2 := Finset.mem_inter.mp h1.1
      have hsw : ω ∈ rt.eventW ∅ rt.I_mem_components_empty w := h2.1
      have hH : ω ∈ H := h2.2
      have hXu : ω ∈ rt.eventXu v (rt.argmaxCond B hpos hE hn H v w) := h1.2
      have hw : rt.restrictW ω.2 rt.I = w :=
        rt.localW_eq_of_mem_eventW hsw
      refine Finset.mem_inter.mpr ⟨?_, hsw⟩
      refine Finset.mem_inter.mpr ⟨hH, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [qv]
      rw [hw]
      exact (rt.mem_eventXu v (rt.argmaxCond B hpos hE hn H v w) ω).mp hXu
    · intro h
      have hE' : ω ∈ E := (Finset.mem_inter.mp h).1
      have hsw : ω ∈ rt.eventW ∅ rt.I_mem_components_empty w :=
        (Finset.mem_inter.mp h).2
      have hH : ω ∈ H := (Finset.mem_inter.mp hE').1
      have hqv : ω.1 v = qv ω.2 :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hE').2).2
      have hw : rt.restrictW ω.2 rt.I = w :=
        rt.localW_eq_of_mem_eventW hsw
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨hsw, hH⟩
      · rw [rt.mem_eventXu]
        dsimp only [qv] at hqv
        rw [hw] at hqv
        exact hqv
  calc
    (∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtom B hpos hE H v
            (rt.argmaxCond B hpos hE hn H v w) w) =
      ∑ w, p.prob (rt.eventW ∅ rt.I_mem_components_empty w ∩ H ∩
        rt.eventXu v (rt.argmaxCond B hpos hE hn H v w)) := by
          apply Finset.sum_congr rfl
          intro w _
          exact hterm w
    _ = ∑ w, p.prob (E ∩ rt.eventW ∅ rt.I_mem_components_empty w) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [hset w]
    _ = p.prob E := by
          have hpartition := prob_eq_sum_prob_fiber p E
            (fun ω : rt.Sample U => rt.localW rt.I ω)
          simpa [rt.eventW_eq_localW] using hpartition.symm

lemma condAtomMaxSum_expect_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (η : ℝ)
    (hUnsel : ∀ (v : ↥rt.I) (q : (↥rt.R → U) → U),
      (rt.terminalLaw B hpos hE).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = q ω.2)) ≤ η) :
    (∑ w : ↥(rt.Rset rt.I) → U,
      (rt.terminalLaw B hpos hE).prob
          (rt.eventW ∅ rt.I_mem_components_empty w) *
        rt.condAtomMaxSum B hpos hE hn H w)
    ≤ (Fintype.card ↥rt.I : ℝ) * η := by
  classical
  let p := rt.terminalLaw B hpos hE
  have hswap :
      (∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtomMaxSum B hpos hE hn H w) =
      ∑ v : ↥rt.I, ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtom B hpos hE H v
            (rt.argmaxCond B hpos hE hn H v w) w := by
    change (∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          (∑ v : ↥rt.I, rt.condAtom B hpos hE H v
            (rt.argmaxCond B hpos hE hn H v w) w)) =
      ∑ v : ↥rt.I, ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtom B hpos hE H v
            (rt.argmaxCond B hpos hE hn H v w) w
    calc
      (∑ w : ↥(rt.Rset rt.I) → U,
          p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
            (∑ v : ↥rt.I, rt.condAtom B hpos hE H v
              (rt.argmaxCond B hpos hE hn H v w) w)) =
        ∑ w : ↥(rt.Rset rt.I) → U, ∑ v : ↥rt.I,
          p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
            rt.condAtom B hpos hE H v
              (rt.argmaxCond B hpos hE hn H v w) w := by
            apply Finset.sum_congr rfl
            intro w _
            rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  rw [hswap]
  calc
    (∑ v : ↥rt.I, ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtom B hpos hE H v
            (rt.argmaxCond B hpos hE hn H v w) w) =
      ∑ v : ↥rt.I, p.prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = rt.argmaxCond B hpos hE hn H v
            (rt.restrictW ω.2 rt.I))) := by
          apply Finset.sum_congr rfl
          intro v _
          exact rt.sum_condAtom_eq_prob B hpos hE hn H v
    _ ≤ ∑ v : ↥rt.I, η := by
          apply Finset.sum_le_sum
          intro v _
          let qv : (↥rt.R → U) → U := fun r =>
            rt.argmaxCond B hpos hE hn H v (rt.restrictW r rt.I)
          have h := hUnsel v qv
          simpa [qv] using h
    _ = (Fintype.card ↥rt.I : ℝ) * η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma phaseCoords_empty_injective_of_W_injective (ω : rt.Sample U)
    (hW : Function.Injective ω.2) :
    Function.Injective
      (rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω) := by
  classical
  intro z1 z2 h
  cases z1 with
  | inl a => exact (Finset.notMem_empty a.1 a.2).elim
  | inr r1 =>
    cases z2 with
    | inl a => exact (Finset.notMem_empty a.1 a.2).elim
    | inr r2 =>
      have hR : rt.Rset (rt.I \ ∅) = rt.R := by simpa using rt.Rset_I_eq
      let r1root : ↥rt.R := ⟨r1.1, by rw [← hR]; exact r1.2⟩
      let r2root : ↥rt.R := ⟨r2.1, by rw [← hR]; exact r2.2⟩
      have hmem : ω ∈ rt.phaseFiber (D := ∅) (Finset.empty_subset rt.I)
          (rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω) :=
        (rt.mem_phaseFiber).mpr rfl
      have hcoord1 :
          rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω
              (Sum.inr r1) =
            rt.fullMap ω r1root.1 := by
        have hc := rt.phaseCoords_inr_eq_fullMap (D := ∅)
          (hDI := Finset.empty_subset rt.I)
          (l := rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω)
          (ω := ω) (hω := hmem) (r := r1root)
          (by simpa using r1.2)
        simpa using hc
      have hcoord2 :
          rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω
              (Sum.inr r2) =
            rt.fullMap ω r2root.1 := by
        have hc := rt.phaseCoords_inr_eq_fullMap (D := ∅)
          (hDI := Finset.empty_subset rt.I)
          (l := rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω)
          (ω := ω) (hω := hmem) (r := r2root)
          (by simpa using r2.2)
        simpa using hc
      have hfull : rt.fullMap ω r1root.1 = rt.fullMap ω r2root.1 := by
        rw [← hcoord1, ← hcoord2]
        exact h
      have hrootval : r1root.1 = r2root.1 := by
        have h2 : ω.2 r1root = ω.2 r2root := by
          rw [← rt.fullMap_root (r := r1root) ω,
            ← rt.fullMap_root (r := r2root) ω]
          exact hfull
        exact congrArg Subtype.val (hW h2)
      have hr12 : r1 = r2 := by
        apply Subtype.ext
        exact hrootval
      exact congrArg Sum.inr hr12

lemma phaseMean_empty_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ : ℝ)
    (ω : rt.Sample U) :
    rt.phaseMean B hpos hE ∅ (rt.ordinaryRootKernel B hpos)
        (rt.terminalPhaseWeight B hpos hE hn H δ)
        (J := rt.I) rt.I_mem_components_empty
        (rt.localW rt.I ω) (rt.localB rt.I ω) =
      if rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) ≤ δ then
        condProb (rt.terminalLaw B hpos hE)
          (rt.eventW ∅ rt.I_mem_components_empty (rt.localW rt.I ω)) H
      else 0 := by
  change (rt.terminalLaw B hpos hE).condExpect
      (rt.localEvent (D := ∅) rt.I_mem_components_empty
        (rt.localW rt.I ω) (rt.localB rt.I ω))
      (fun ω' : rt.Sample U =>
        rt.terminalPhaseWeight B hpos hE hn H δ rt.I
          (rt.localX rt.I_mem_components_empty ω')
          (rt.localW rt.I ω') (rt.localB rt.I ω')) =
    if rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) ≤ δ then
      condProb (rt.terminalLaw B hpos hE)
        (rt.eventW ∅ rt.I_mem_components_empty (rt.localW rt.I ω)) H
    else 0
  exact rt.terminalPhaseWeight_mean_eq B hpos hE hn H δ
    (rt.localW rt.I ω) (rt.localB rt.I ω)

lemma H_subset_root_injective (B : BipartiteHost U) {H : Finset (rt.Sample U)}
    (hH_sub : H ⊆ rt.initialAcceptanceEvent B) :
    ∀ ω ∈ H, Function.Injective ω.2 := by
  intro ω hω
  have hgood : IsGood rt.G rt.colour B ∅ (rt.fullMap ω) :=
    (rt.mem_initialAcceptanceEvent B ω).mp (hH_sub hω)
  have hfull : Function.Injective (rt.fullMap ω) := hgood.2.1
  intro r1 r2 h12
  have h1 := rt.fullMap_root (r := r1) ω
  have h2 := rt.fullMap_root (r := r2) ω
  have hfullEq : rt.fullMap ω r1.1 = rt.fullMap ω r2.1 := by
    rw [h1, h2, h12]
  exact Subtype.ext (hfull hfullEq)

lemma phaseEventPred_empty_of_mem_H (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ τ : ℝ)
    (hH_sub : H ⊆ rt.initialAcceptanceEvent B) (hτ : 0 < τ)
    {ω : rt.Sample U} (hω : ω ∈ H)
    (ht : rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) ≤ δ)
    (hβ : τ ≤ condProb (rt.terminalLaw B hpos hE)
      (rt.eventW ∅ rt.I_mem_components_empty (rt.localW rt.I ω)) H) :
    rt.phaseEventPred B hpos hE ∅ (Finset.empty_subset rt.I)
      (rt.ordinaryRootKernel B hpos)
      (rt.terminalPhaseWeight B hpos hE hn H δ) τ ω := by
  classical
  refine ⟨?_, ?_⟩
  · exact rt.phaseCoords_empty_injective_of_W_injective ω
      (rt.H_subset_root_injective B hH_sub ω hω)
  · intro J hJ
    have hJeq : J = rt.I := by
      have hmem : J ∈ ({rt.I} : Finset (Finset V)) := by
        rw [← rt.components_empty_eq]
        exact hJ
      exact Finset.mem_singleton.mp hmem
    subst hJeq
    rw [rt.phaseMean_empty_eq B hpos hE hn H δ ω]
    rw [if_pos ht]
    exact hβ

lemma prob_eventW_sum (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G) :
    (∑ w : ↥(rt.Rset rt.I) → U,
      (rt.terminalLaw B hpos hE).prob
        (rt.eventW ∅ rt.I_mem_components_empty w)) = 1 := by
  classical
  have h := prob_eq_sum_prob_fiber (rt.terminalLaw B hpos hE)
    (Finset.univ : Finset (rt.Sample U))
    (fun ω : rt.Sample U => rt.localW rt.I ω)
  rw [FinProb.prob_univ] at h
  simpa [rt.eventW_eq_localW] using h.symm

lemma condAtomMaxSum_nonneg (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U))
    (w : ↥(rt.Rset rt.I) → U) :
    0 ≤ rt.condAtomMaxSum B hpos hE hn H w := by
  classical
  change 0 ≤ ∑ v : ↥rt.I, rt.condAtom B hpos hE H v
    (rt.argmaxCond B hpos hE hn H v w) w
  apply Finset.sum_nonneg
  intro v _
  exact condProb_nonneg _ _ _

lemma prob_condAtomMaxSum_gt_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (η δ : ℝ)
    (hUnsel : ∀ (v : ↥rt.I) (q : (↥rt.R → U) → U),
      (rt.terminalLaw B hpos hE).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = q ω.2)) ≤ η)
    (hδ : 0 < δ) :
    (rt.terminalLaw B hpos hE).prob
      (Finset.univ.filter (fun ω : rt.Sample U =>
        rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) > δ))
    ≤ (Fintype.card ↥rt.I : ℝ) * η / δ := by
  classical
  let p := rt.terminalLaw B hpos hE
  let T : Finset (rt.Sample U) :=
    Finset.univ.filter (fun ω : rt.Sample U =>
      rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) > δ)
  change p.prob T ≤ (Fintype.card ↥rt.I : ℝ) * η / δ
  have hpart := prob_eq_sum_prob_fiber p T
    (fun ω : rt.Sample U => rt.localW rt.I ω)
  have hle : ∀ w : ↥(rt.Rset rt.I) → U,
      p.prob (T ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w))
      ≤ p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtomMaxSum B hpos hE hn H w / δ := by
    intro w
    by_cases ht : rt.condAtomMaxSum B hpos hE hn H w > δ
    · have hsub : Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) ⊆ T := by
        intro ω hω
        rw [Finset.mem_filter] at hω
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) > δ
        rw [hω.2]
        exact ht
      have hinter : T ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) =
          Finset.univ.filter (fun ω : rt.Sample U => rt.localW rt.I ω = w) :=
        Finset.inter_eq_right.mpr hsub
      rw [hinter]
      rw [← rt.eventW_eq_localW (D := ∅) (Uset := rt.I)
        rt.I_mem_components_empty w]
      have hge1 : (1 : ℝ) ≤ rt.condAtomMaxSum B hpos hE hn H w / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      calc p.prob (rt.eventW ∅ rt.I_mem_components_empty w)
          = p.prob (rt.eventW ∅ rt.I_mem_components_empty w) * 1 := by ring
        _ ≤ p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
              (rt.condAtomMaxSum B hpos hE hn H w / δ) := by
              exact mul_le_mul_of_nonneg_left hge1 (p.prob_nonneg _)
        _ = p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
              rt.condAtomMaxSum B hpos hE hn H w / δ := by ring
    · have hnot : ¬ rt.condAtomMaxSum B hpos hE hn H w > δ := ht
      have hdisj : T ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) = ∅ := by
        ext ω
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false]
        intro h
        have ht' : rt.condAtomMaxSum B hpos hE hn H
            (rt.localW rt.I ω) > δ := by
          simpa [T] using h.1
        rw [h.2] at ht'
        exact (not_lt_of_ge (le_of_not_gt hnot)) ht'
      rw [hdisj]
      simp only [FinProb.prob_empty]
      have hnonneg : 0 ≤ p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtomMaxSum B hpos hE hn H w / δ := by
        apply div_nonneg
        · exact mul_nonneg (p.prob_nonneg _)
            (rt.condAtomMaxSum_nonneg B hpos hE hn H w)
        · exact le_of_lt hδ
      exact hnonneg
  calc p.prob T = ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (T ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w)) := hpart
    _ ≤ ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtomMaxSum B hpos hE hn H w / δ := by
          apply Finset.sum_le_sum
          intro w _
          exact hle w
    _ = (∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) *
          rt.condAtomMaxSum B hpos hE hn H w) / δ := by
          rw [Finset.sum_div]
    _ ≤ ((Fintype.card ↥rt.I : ℝ) * η) / δ := by
          apply div_le_div_of_nonneg_right
          · exact rt.condAtomMaxSum_expect_le B hpos hE hn H η hUnsel
          · exact le_of_lt hδ

lemma prob_H_inter_beta_lt_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (τ : ℝ) (hτ : 0 < τ) :
    (rt.terminalLaw B hpos hE).prob
      (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
        condProb (rt.terminalLaw B hpos hE)
          (rt.eventW ∅ rt.I_mem_components_empty (rt.localW rt.I ω)) H < τ))
    ≤ τ := by
  classical
  let p := rt.terminalLaw B hpos hE
  let C : Finset (rt.Sample U) :=
    Finset.univ.filter (fun ω : rt.Sample U =>
      condProb p (rt.eventW ∅ rt.I_mem_components_empty (rt.localW rt.I ω)) H < τ)
  change p.prob (H ∩ C) ≤ τ
  have hpart := prob_eq_sum_prob_fiber p (H ∩ C)
    (fun ω : rt.Sample U => rt.localW rt.I ω)
  have hle : ∀ w : ↥(rt.Rset rt.I) → U,
      p.prob ((H ∩ C) ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w))
      ≤ τ * p.prob (rt.eventW ∅ rt.I_mem_components_empty w) := by
    intro w
    by_cases hb : condProb p (rt.eventW ∅ rt.I_mem_components_empty w) H < τ
    · have hsub : Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) ⊆ C := by
        intro ω hω
        rw [Finset.mem_filter] at hω
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change condProb p (rt.eventW ∅ rt.I_mem_components_empty
          (rt.localW rt.I ω)) H < τ
        rw [hω.2]
        exact hb
      have hinter : C ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) =
          Finset.univ.filter (fun ω : rt.Sample U => rt.localW rt.I ω = w) :=
        Finset.inter_eq_right.mpr hsub
      have hset : (H ∩ C) ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) =
          H ∩ rt.eventW ∅ rt.I_mem_components_empty w := by
        calc (H ∩ C) ∩ Finset.univ.filter
              (fun ω : rt.Sample U => rt.localW rt.I ω = w) =
            H ∩ (C ∩ Finset.univ.filter
              (fun ω : rt.Sample U => rt.localW rt.I ω = w)) := by
                rw [Finset.inter_assoc]
          _ = H ∩ Finset.univ.filter
              (fun ω : rt.Sample U => rt.localW rt.I ω = w) := by
                rw [hinter]
          _ = H ∩ rt.eventW ∅ rt.I_mem_components_empty w := by
                rw [rt.eventW_eq_localW (D := ∅) (Uset := rt.I)
                  rt.I_mem_components_empty w]
      rw [hset]
      have hprob := prob_inter_eq_prob_mul_condProb p
        (rt.eventW ∅ rt.I_mem_components_empty w) H
      rw [Finset.inter_comm] at hprob
      rw [hprob]
      rw [mul_comm τ (p.prob (rt.eventW ∅ rt.I_mem_components_empty w))]
      exact mul_le_mul_of_nonneg_left (le_of_lt hb) (p.prob_nonneg _)
    · have hnot : ¬ condProb p (rt.eventW ∅ rt.I_mem_components_empty w) H < τ := hb
      have hdisj : (H ∩ C) ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w) = ∅ := by
        ext ω
        constructor
        · intro h
          have h1 := Finset.mem_inter.mp h
          have hC : ω ∈ C := (Finset.mem_inter.mp h1.1).2
          have hw : rt.localW rt.I ω = w :=
            (Finset.mem_filter.mp h1.2).2
          have hβ : condProb p (rt.eventW ∅ rt.I_mem_components_empty
              (rt.localW rt.I ω)) H < τ := by
            simpa [C] using hC
          rw [hw] at hβ
          exact ((not_lt_of_ge (le_of_not_gt hnot)) hβ).elim
        · intro h
          exact (Finset.notMem_empty ω h).elim
      rw [hdisj]
      simp only [FinProb.prob_empty]
      exact mul_nonneg (le_of_lt hτ) (p.prob_nonneg _)
  calc p.prob (H ∩ C) = ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob ((H ∩ C) ∩ Finset.univ.filter
          (fun ω : rt.Sample U => rt.localW rt.I ω = w)) := hpart
    _ ≤ ∑ w : ↥(rt.Rset rt.I) → U,
        τ * p.prob (rt.eventW ∅ rt.I_mem_components_empty w) := by
          apply Finset.sum_le_sum
          intro w _
          exact hle w
    _ = τ * ∑ w : ↥(rt.Rset rt.I) → U,
        p.prob (rt.eventW ∅ rt.I_mem_components_empty w) := by
          rw [Finset.mul_sum]
    _ = τ := by
          rw [rt.prob_eventW_sum B hpos hE]
          ring

lemma phaseEvent_prob_ge (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ τ cH η : ℝ)
    (hH_sub : H ⊆ rt.initialAcceptanceEvent B)
    (hHpos : cH ≤ (rt.terminalLaw B hpos hE).prob H)
    (hUnsel : ∀ (v : ↥rt.I) (q : (↥rt.R → U) → U),
      (rt.terminalLaw B hpos hE).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = q ω.2)) ≤ η)
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hsmall : (Fintype.card ↥rt.I : ℝ) * η / δ + τ ≤ cH / 2) :
    cH / 2 ≤
      (rt.terminalLaw B hpos hE).prob
        (rt.phaseEvent B hpos hE ∅ (Finset.empty_subset rt.I)
          (rt.ordinaryRootKernel B hpos)
          (rt.terminalPhaseWeight B hpos hE hn H δ) τ) := by
  classical
  let p := rt.terminalLaw B hpos hE
  let Tbig : Finset (rt.Sample U) :=
    Finset.univ.filter (fun ω : rt.Sample U =>
      rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) > δ)
  let C : Finset (rt.Sample U) :=
    Finset.univ.filter (fun ω : rt.Sample U =>
      condProb p (rt.eventW ∅ rt.I_mem_components_empty
        (rt.localW rt.I ω)) H < τ)
  let S : Finset (rt.Sample U) :=
    H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
      rt.condAtomMaxSum B hpos hE hn H (rt.localW rt.I ω) ≤ δ ∧
        τ ≤ condProb p (rt.eventW ∅ rt.I_mem_components_empty
          (rt.localW rt.I ω)) H)
  have hSsubH : S ⊆ H := Finset.inter_subset_left
  have hSsubPhase : S ⊆
      rt.phaseEvent B hpos hE ∅ (Finset.empty_subset rt.I)
        (rt.ordinaryRootKernel B hpos)
        (rt.terminalPhaseWeight B hpos hE hn H δ) τ := by
    intro ω hω
    have h1 := Finset.mem_inter.mp hω
    have hH : ω ∈ H := h1.1
    have h2 := Finset.mem_filter.mp h1.2
    have ht : rt.condAtomMaxSum B hpos hE hn H
        (rt.localW rt.I ω) ≤ δ := h2.2.1
    have hβ : τ ≤ condProb p (rt.eventW ∅ rt.I_mem_components_empty
        (rt.localW rt.I ω)) H := h2.2.2
    change ω ∈ (Finset.univ : Finset (rt.Sample U)).filter
      (fun ω : rt.Sample U =>
        rt.phaseEventPred B hpos hE ∅ (Finset.empty_subset rt.I)
          (rt.ordinaryRootKernel B hpos)
          (rt.terminalPhaseWeight B hpos hE hn H δ) τ ω)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      rt.phaseEventPred_empty_of_mem_H B hpos hE hn H δ τ
      hH_sub hτ hH ht hβ
      ⟩
  have hbad : H \ S ⊆ (H ∩ Tbig) ∪ (H ∩ C) := by
    intro ω hω
    have hH : ω ∈ H := (Finset.mem_sdiff.mp hω).1
    have hnotS : ω ∉ S := (Finset.mem_sdiff.mp hω).2
    by_cases ht : rt.condAtomMaxSum B hpos hE hn H
        (rt.localW rt.I ω) > δ
    · apply Finset.mem_union_left
      exact Finset.mem_inter.mpr ⟨hH, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ht⟩⟩
    · have htle : rt.condAtomMaxSum B hpos hE hn H
          (rt.localW rt.I ω) ≤ δ := le_of_not_gt ht
      by_cases hβ : condProb p (rt.eventW ∅ rt.I_mem_components_empty
          (rt.localW rt.I ω)) H < τ
      · apply Finset.mem_union_right
        exact Finset.mem_inter.mpr ⟨hH, by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hβ⟩⟩
      · have hβge : τ ≤ condProb p (rt.eventW ∅ rt.I_mem_components_empty
            (rt.localW rt.I ω)) H := le_of_not_gt hβ
        have hmemS : ω ∈ S := by
          refine Finset.mem_inter.mpr ⟨hH, ?_⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, htle, hβge⟩
        exact (hnotS hmemS).elim
  have hprobH : p.prob H = p.prob S + p.prob (H \ S) := by
    have h := FinProb.prob_inter_add_prob_sdiff p H S
    rw [Finset.inter_eq_right.mpr hSsubH] at h
    exact h.symm
  have hprob_bad : p.prob (H \ S) ≤ p.prob Tbig + p.prob (H ∩ C) := by
    calc p.prob (H \ S) ≤ p.prob ((H ∩ Tbig) ∪ (H ∩ C)) :=
          p.prob_mono hbad
      _ ≤ p.prob (H ∩ Tbig) + p.prob (H ∩ C) :=
          FinProb.prob_union_le p (H ∩ Tbig) (H ∩ C)
      _ ≤ p.prob Tbig + p.prob (H ∩ C) := by
          have h1 := p.prob_mono (Finset.inter_subset_right :
            H ∩ Tbig ⊆ Tbig)
          linarith
  have hTle := rt.prob_condAtomMaxSum_gt_le B hpos hE hn H η δ hUnsel hδ
  have hCle := rt.prob_H_inter_beta_lt_le B hpos hE hn H τ hτ
  have hSge : cH / 2 ≤ p.prob S := by
    linarith
  calc cH / 2 ≤ p.prob S := hSge
    _ ≤ p.prob (rt.phaseEvent B hpos hE ∅ (Finset.empty_subset rt.I)
        (rt.ordinaryRootKernel B hpos)
        (rt.terminalPhaseWeight B hpos hE hn H δ) τ) :=
          p.prob_mono hSsubPhase

theorem terminalPhase_isPhase (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ τ cH η : ℝ)
    (hH_sub : H ⊆ rt.initialAcceptanceEvent B)
    (hHpos : cH ≤ (rt.terminalLaw B hpos hE).prob H)
    (hcH : 0 < cH)
    (hUnsel : ∀ (v : ↥rt.I) (q : (↥rt.R → U) → U),
      (rt.terminalLaw B hpos hE).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = q ω.2)) ≤ η)
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hsmall : (Fintype.card ↥rt.I : ℝ) * η / δ + τ ≤ cH / 2) :
    rt.IsPhase B hpos hE ∅ (Finset.empty_subset rt.I)
      (rt.ordinaryRootKernel B hpos)
      (rt.terminalPhaseWeight B hpos hE hn H δ) δ τ (cH / 2) := by
  classical
  refine ⟨hτ, by linarith, le_of_lt hδ, ?_, ?_, ?_⟩
  · exact rt.terminalPhaseWeight_support B hpos hE hn H δ hH_sub
  · exact rt.terminalPhaseWeight_atomBound B hpos hE hn H δ hδ.le
  · exact rt.phaseEvent_prob_ge B hpos hE hn H δ τ cH η
      hH_sub hHpos hUnsel hδ hτ hsmall

theorem terminalPhaseCopy_from_H (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n) (H : Finset (rt.Sample U)) (δ τ cH η : ℝ)
    (k : ℕ)
    (hH_sub : H ⊆ rt.initialAcceptanceEvent B)
    (hHpos : cH ≤ (rt.terminalLaw B hpos hE).prob H)
    (hcH : 0 < cH)
    (hUnsel : ∀ (v : ↥rt.I) (q : (↥rt.R → U) → U),
      (rt.terminalLaw B hpos hE).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 v = q ω.2)) ≤ η)
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hsmall : (Fintype.card ↥rt.I : ℝ) * η / δ + τ ≤ cH / 2)
    (hk : 0 < k)
    (hpack : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (k : ℝ) +
      (Fintype.card ↥rt.I : ℝ) * δ * (rt.R.card : ℝ) ≤ τ) :
    HasClassPreservingCopy rt k B := by
  classical
  exact rt.terminalPhaseCopy B hpos hE (rt.ordinaryRootKernel B hpos)
    (rt.terminalPhaseWeight B hpos hE hn H δ) δ τ (cH / 2) k
    (rt.terminalPhase_isPhase B hpos hE hn H δ τ cH η
      hH_sub hHpos hcH hUnsel hδ hτ hsmall)
    hk hδ hpack

end LeafRootedTree

end LeafCondition
