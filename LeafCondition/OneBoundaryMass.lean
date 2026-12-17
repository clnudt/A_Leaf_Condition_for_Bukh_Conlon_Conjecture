import LeafCondition.PhaseClassHomSupport

/-!
# The one-boundary accepted mass

For a component `Uset` with a single boundary vertex, this file defines the
eligible tuples `(f, b)` of distinct root and boundary images with conditional
mean at least `τ`, the good event, and its accepted mass.  It proves the lower
bound `τ * c0` for the accepted mass from the phase event.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The eligible set of boundary records in the one-boundary case is the unique
record with value `b` at the boundary vertex. -/
lemma localB_eq_boundaryRecord_of_card_one {Uset : Finset V}
    (hbound : (rt.Bset Uset).card = 1) (yI : ↥rt.I)
    (hyB : yI.1 ∈ rt.Bset Uset)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (ω : rt.Sample U) :
    rt.localB Uset ω = rt.boundaryRecord Uset yI (ω.1 yI) z := by
  classical
  obtain ⟨y, hBset⟩ := Finset.card_eq_one.mp hbound
  have hy : yI.1 = y := by
    rw [hBset] at hyB
    exact Finset.mem_singleton.mp hyB
  have hBset' : rt.Bset Uset = {yI.1} := by
    rw [hBset, ← hy]
  have hz : rt.zOnB Uset yI.1 ω.1 = z := by
    funext x
    have hx := x.2
    rw [Finset.mem_sdiff] at hx
    have hsub : rt.Bset Uset ⊆ ({yI.1} : Finset V) := by rw [hBset']
    have hxeq : x.1 = yI.1 := Finset.mem_singleton.mp (hsub hx.1)
    exact (hx.2 (Finset.mem_singleton.mpr hxeq)).elim
  exact (rt.localB_eq_boundaryRecord_iff yI hyB ω (ω.1 yI) z).mpr ⟨hz, rfl⟩

/-- In the one-boundary case the local event is the fiber of `(W_U, X_y)`. -/
lemma localEvent_oneBoundary_eq {Uset : Finset V}
    (hbound : (rt.Bset Uset).card = 1) {D : Finset V}
    (hU : Uset ∈ rt.components D) (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U) :
    rt.localEvent hU f (rt.boundaryRecord Uset yI b z) =
      rt.eventW D hU f ∩ rt.eventXy yI b := by
  classical
  obtain ⟨y, hBset⟩ := Finset.card_eq_one.mp hbound
  have hy : yI.1 = y := by
    rw [hBset] at hyB
    exact Finset.mem_singleton.mp hyB
  have hBset' : rt.Bset Uset = {yI.1} := by
    rw [hBset, ← hy]
  have hz : ∀ ω : rt.Sample U, rt.zOnB Uset yI.1 ω.1 = z := by
    intro ω
    funext x
    have hx := x.2
    rw [Finset.mem_sdiff] at hx
    have hsub : rt.Bset Uset ⊆ ({yI.1} : Finset V) := by rw [hBset']
    have hxeq : x.1 = yI.1 := Finset.mem_singleton.mp (hsub hx.1)
    exact (hx.2 (Finset.mem_singleton.mpr hxeq)).elim
  rw [rt.eventW_eq_localW D hU f]
  ext ω
  unfold localEvent eventXy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨h.1, ((rt.localB_eq_boundaryRecord_iff yI hyB ω b z).mp h.2).2⟩
  · intro h
    exact ⟨h.1, (rt.localB_eq_boundaryRecord_iff yI hyB ω b z).mpr ⟨hz ω, h.2⟩⟩

/-- A root record of a local embedding is injective. -/
lemma IsLocalEmbedding.root_injective {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) : Function.Injective wJ := by
  intro r1 r2 hw
  have hfun : rt.localFun xJ wJ xB (Sum.inr (Sum.inl r1)) =
      rt.localFun xJ wJ xB (Sum.inr (Sum.inl r2)) := by
    change wJ r1 = wJ r2
    exact hw
  have hsum := h.1 hfun
  exact Sum.inl.inj (Sum.inr.inj hsum)

/-- Root images and boundary images of a local embedding are disjoint. -/
lemma IsLocalEmbedding.root_ne_boundary {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) :
    ∀ (r : ↥(rt.Rset J)) (b : ↥(rt.Bset J)), wJ r ≠ xB b := by
  intro r b hw
  have hfun : rt.localFun xJ wJ xB (Sum.inr (Sum.inl r)) =
      rt.localFun xJ wJ xB (Sum.inr (Sum.inr b)) := by
    change wJ r = xB b
    exact hw
  have hsum : Sum.inl r = Sum.inr b := Sum.inr.inj (h.1 hfun)
  nomatch hsum

/-- The interior image avoids the root images of a local embedding. -/
lemma IsLocalEmbedding.inner_ne_root {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) :
    ∀ (v : ↥J) (r : ↥(rt.Rset J)), xJ v ≠ wJ r := by
  intro v r hv
  have hfun : rt.localFun xJ wJ xB (Sum.inl v) =
      rt.localFun xJ wJ xB (Sum.inr (Sum.inl r)) := by
    change xJ v = wJ r
    exact hv
  have hsum := h.1 hfun
  nomatch hsum

/-- The interior image avoids the boundary images of a local embedding. -/
lemma IsLocalEmbedding.inner_ne_boundary {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) :
    ∀ (v : ↥J) (b : ↥(rt.Bset J)), xJ v ≠ xB b := by
  intro v b hv
  have hfun : rt.localFun xJ wJ xB (Sum.inl v) =
      rt.localFun xJ wJ xB (Sum.inr (Sum.inr b)) := by
    change xJ v = xB b
    exact hv
  have hsum := h.1 hfun
  nomatch hsum

/-- The interior image of a local embedding is disjoint from its root image. -/
lemma IsLocalEmbedding.disjoint_image_root {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) :
    Disjoint (Finset.univ.image xJ) (Finset.univ.image wJ) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hz2
  exact (LeafRootedTree.IsLocalEmbedding.inner_ne_root rt h v r) hr.symm

/-- The interior image of a local embedding is disjoint from its boundary
image. -/
lemma IsLocalEmbedding.disjoint_image_boundary {B : BipartiteHost U} {J : Finset V}
    {xJ : ↥J → U} {wJ : ↥(rt.Rset J) → U} {xB : ↥(rt.Bset J) → U}
    (h : rt.IsLocalEmbedding B xJ wJ xB) :
    Disjoint (Finset.univ.image xJ) (Finset.univ.image xB) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz2
  exact (LeafRootedTree.IsLocalEmbedding.inner_ne_boundary rt h v b) hb.symm

/-- The eligible tuples `(f, b)` in the one-boundary case. -/
def OneBoundaryGoodPair
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U) : Prop :=
  Function.Injective f ∧ (∀ r : ↥(rt.Rset Uset), f r ≠ b) ∧
    0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)) ∧
    τ ≤ rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z0)

/-- The good event of the one-boundary argument. -/
noncomputable def oneBoundaryGoodEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω =>
    rt.OneBoundaryGoodPair B hpos hE D K h hU yI hyB τ z0
      (rt.localW Uset ω) (ω.1 yI))

/-- The accepted mass on the good event. -/
noncomputable def oneBoundaryAcceptedMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U) : ℝ :=
  ∑ ω ∈ rt.oneBoundaryGoodEvent B hpos hE D K h hU yI hyB τ z0,
    (rt.innerPhaseLaw B hpos hE D K).mass ω * rt.localWeight h hU ω

set_option maxHeartbeats 1000000 in
/-- The phase event is contained in the good event in the one-boundary case. -/
lemma phaseEvent_subset_oneBoundaryGoodEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (hbound : (rt.Bset Uset).card = 1)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U) :
    rt.phaseEvent B hpos hE D hDI K h τ ⊆
      rt.oneBoundaryGoodEvent B hpos hE D K h hU yI hyB τ z0 := by
  classical
  intro ω hω
  have hpred : rt.phaseEventPred B hpos hE D hDI K h τ ω := by
    have hmem := hω
    simpa [phaseEvent] using hmem
  have hmean := hpred.2 Uset hU
  have hlocalB := rt.localB_eq_boundaryRecord_of_card_one hbound yI hyB z0 ω
  rw [hlocalB] at hmean
  let f := rt.localW Uset ω
  let b := ω.1 yI
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  have hEpos : 0 < (rt.innerPhaseLaw B hpos hE D K).prob E := by
    by_contra hle
    have hzero : (rt.innerPhaseLaw B hpos hE D K).prob E = 0 :=
      le_antisymm (le_of_not_gt hle) (FinProb.prob_nonneg _ _)
    have hmean0 : rt.phaseMean B hpos hE D K h hU f
        (rt.boundaryRecord Uset yI b z0) = 0 := by
      unfold phaseMean
      rw [FinProb.condExpect]
      change (∑ a ∈ E, (rt.innerPhaseLaw B hpos hE D K).mass a *
        rt.localWeight h hU a) / (rt.innerPhaseLaw B hpos hE D K).prob E = 0
      rw [hzero]
      simp
    linarith [hmean, hphase.1]
  have hmeanpos : 0 < rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z0) := lt_of_lt_of_le hphase.1 hmean
  have hcondpos : 0 < (rt.innerPhaseLaw B hpos hE D K).condExpect E
      (fun ω => rt.localWeight h hU ω) := by
    change 0 < rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z0)
    exact hmeanpos
  have hnn : ∀ ω : rt.Sample U, 0 ≤ rt.localWeight h hU ω := fun ω =>
    (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω)).1
  obtain ⟨ω', hω'E, _hmass, hω'pos⟩ :=
    LeafCondition.exists_pos_of_condExpect_pos (rt.innerPhaseLaw B hpos hE D K) E hnn hcondpos
  have hω'loc := (hphase.2.2.2.1 Uset hU (rt.localX hU ω') (rt.localW Uset ω')
    (rt.localB Uset ω')).2.2 hω'pos
  have hω'localW : rt.localW Uset ω' = f := by
    have hmem := hω'E
    unfold localEvent at hmem
    exact (Finset.mem_filter.mp hmem).2.1
  have hω'localB : rt.localB Uset ω' = rt.boundaryRecord Uset yI b z0 := by
    have hmem := hω'E
    unfold localEvent at hmem
    exact (Finset.mem_filter.mp hmem).2.2
  have hrootinj : Function.Injective f := by
    rw [← hω'localW]
    exact LeafRootedTree.IsLocalEmbedding.root_injective rt hω'loc
  have hrootne : ∀ r : ↥(rt.Rset Uset), f r ≠ b := by
    intro r
    rw [← hω'localW]
    have hne := LeafRootedTree.IsLocalEmbedding.root_ne_boundary rt hω'loc r
      ⟨yI.1, hyB⟩
    rw [hω'localB] at hne
    have hval := rt.boundaryRecord_apply_eq Uset yI b z0 ⟨yI.1, hyB⟩ rfl
    rwa [hval] at hne
  unfold oneBoundaryGoodEvent
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  exact ⟨hrootinj, hrootne, hEpos, hmean⟩

set_option maxHeartbeats 1000000 in
/-- The accepted mass on the one-boundary good event is at least `τ * c0`. -/
lemma oneBoundaryAcceptedMass_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (hbound : (rt.Bset Uset).card = 1)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U) :
    τ * c0 ≤ rt.oneBoundaryAcceptedMass B hpos hE D K h hU yI hyB τ z0 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let P := (↥(rt.Rset Uset) → U) × U
  let F : P → Finset (rt.Sample U) := fun q =>
    rt.eventW D hU q.1 ∩ rt.eventXy yI q.2
  let Gset : Finset P := Finset.univ.filter (fun q =>
    rt.OneBoundaryGoodPair B hpos hE D K h hU yI hyB τ z0 q.1 q.2)
  let E := rt.oneBoundaryGoodEvent B hpos hE D K h hU yI hyB τ z0
  have hEeq : E = Gset.biUnion F := by
    ext ω
    constructor
    · intro hω
      have hω' : ω ∈ rt.oneBoundaryGoodEvent B hpos hE D K h hU yI hyB τ z0 := by
        simpa only [E] using hω
      unfold oneBoundaryGoodEvent at hω'
      rw [Finset.mem_filter] at hω'
      have hgood := hω'.2
      have hmem : (rt.localW Uset ω, ω.1 yI) ∈ Gset := by
        unfold Gset
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hgood⟩
      have hωF : ω ∈ F (rt.localW Uset ω, ω.1 yI) := by
        unfold F
        rw [Finset.mem_inter]
        constructor
        · rw [rt.eventW_eq_localW D hU]
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, rfl⟩
        · unfold eventXy
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_, hmem, hωF⟩
    · intro hω
      rw [Finset.mem_biUnion] at hω
      obtain ⟨q, hqG, hωq⟩ := hω
      have hqgood : rt.OneBoundaryGoodPair B hpos hE D K h hU yI hyB τ z0
          q.1 q.2 := by
        have h := hqG
        unfold Gset at h
        rw [Finset.mem_filter] at h
        exact h.2
      have hq : q = (rt.localW Uset ω, ω.1 yI) := by
        have hωq' := hωq
        unfold F at hωq'
        rw [Finset.mem_inter] at hωq'
        obtain ⟨hW, hX⟩ := hωq'
        have hW' : rt.localW Uset ω = q.1 := by
          have h := hW
          rw [rt.eventW_eq_localW D hU] at h
          rw [Finset.mem_filter] at h
          exact h.2
        have hX' : ω.1 yI = q.2 := by
          have h := hX
          unfold eventXy at h
          rw [Finset.mem_filter] at h
          exact h.2
        exact Prod.ext hW'.symm hX'.symm
      subst q
      change ω ∈ rt.oneBoundaryGoodEvent B hpos hE D K h hU yI hyB τ z0
      unfold oneBoundaryGoodEvent
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hqgood⟩
  have hdisj : (Gset : Set P).PairwiseDisjoint F := by
    intro q1 _ q2 _ hne
    change Disjoint (F q1) (F q2)
    rw [Finset.disjoint_left]
    intro ω hω1 hω2
    have h1 := hω1
    have h2 := hω2
    unfold F at h1 h2
    rw [Finset.mem_inter] at h1 h2
    obtain ⟨hW1, hX1⟩ := h1
    obtain ⟨hW2, hX2⟩ := h2
    have hW1' : rt.localW Uset ω = q1.1 := by
      have h := hW1
      rw [rt.eventW_eq_localW D hU] at h
      rw [Finset.mem_filter] at h
      exact h.2
    have hW2' : rt.localW Uset ω = q2.1 := by
      have h := hW2
      rw [rt.eventW_eq_localW D hU] at h
      rw [Finset.mem_filter] at h
      exact h.2
    have hX1' : ω.1 yI = q1.2 := by
      have h := hX1
      unfold eventXy at h
      rw [Finset.mem_filter] at h
      exact h.2
    have hX2' : ω.1 yI = q2.2 := by
      have h := hX2
      unfold eventXy at h
      rw [Finset.mem_filter] at h
      exact h.2
    exact hne (Prod.ext (hW1'.symm.trans hW2') (hX1'.symm.trans hX2'))
  have hprob_split : p.prob E = ∑ q ∈ Gset, p.prob (F q) := by
    rw [hEeq, FinProb.prob, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro q _
    rw [FinProb.prob]
  have hmass_split : rt.oneBoundaryAcceptedMass B hpos hE D K h hU yI hyB τ z0 =
      ∑ q ∈ Gset, ∑ ω ∈ F q, p.mass ω * rt.localWeight h hU ω := by
    unfold oneBoundaryAcceptedMass
    change ∑ ω ∈ E, p.mass ω * rt.localWeight h hU ω =
      ∑ q ∈ Gset, ∑ ω ∈ F q, p.mass ω * rt.localWeight h hU ω
    rw [hEeq, Finset.sum_biUnion hdisj]
  have hfiber : ∀ q ∈ Gset,
      τ * p.prob (F q) ≤ ∑ ω ∈ F q, p.mass ω * rt.localWeight h hU ω := by
    intro q hq
    have hqgood : rt.OneBoundaryGoodPair B hpos hE D K h hU yI hyB τ z0
        q.1 q.2 := by
      have h := hq
      unfold Gset at h
      rw [Finset.mem_filter] at h
      exact h.2
    have hEeqF : rt.localEvent hU q.1 (rt.boundaryRecord Uset yI q.2 z0) = F q :=
      rt.localEvent_oneBoundary_eq hbound hU yI hyB z0 q.1 q.2
    have hEpos : 0 < p.prob (F q) := by
      rw [← hEeqF]
      exact hqgood.2.2.1
    have hmean := hqgood.2.2.2
    have hEpos' : 0 < p.prob (rt.localEvent hU q.1
        (rt.boundaryRecord Uset yI q.2 z0)) := by rwa [hEeqF]
    have hsum_eq : ∑ ω ∈ F q, p.mass ω * rt.localWeight h hU ω =
        rt.phaseMean B hpos hE D K h hU q.1
          (rt.boundaryRecord Uset yI q.2 z0) * p.prob (F q) := by
      rw [← hEeqF]
      have hcond : rt.phaseMean B hpos hE D K h hU q.1
          (rt.boundaryRecord Uset yI q.2 z0) =
          p.condExpect (rt.localEvent hU q.1
            (rt.boundaryRecord Uset yI q.2 z0))
            (fun ω => rt.localWeight h hU ω) := by
        unfold phaseMean
        rfl
      rw [hcond]
      unfold FinProb.condExpect
      field_simp [ne_of_gt hEpos']
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hmean (le_of_lt hEpos)
  calc
    τ * c0 ≤ τ * p.prob (rt.phaseEvent B hpos hE D hDI K h τ) := by
      exact mul_le_mul_of_nonneg_left hphase.2.2.2.2.2 (le_of_lt hphase.1)
    _ ≤ τ * p.prob E := by
      have hsub := rt.phaseEvent_subset_oneBoundaryGoodEvent B hpos hE D hDI K h
        δ τ c0 hphase hU yI hyB hbound z0
      have hprob := p.prob_mono hsub
      exact mul_le_mul_of_nonneg_left hprob (le_of_lt hphase.1)
    _ = ∑ q ∈ Gset, τ * p.prob (F q) := by
      rw [hprob_split, Finset.mul_sum]
    _ ≤ ∑ q ∈ Gset, ∑ ω ∈ F q, p.mass ω * rt.localWeight h hU ω := by
      exact Finset.sum_le_sum hfiber
    _ = rt.oneBoundaryAcceptedMass B hpos hE D K h hU yI hyB τ z0 :=
      hmass_split.symm

end LeafRootedTree

end LeafCondition
