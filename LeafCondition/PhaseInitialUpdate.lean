import LeafCondition.KernelUpdate
import LeafCondition.PhaseInitialStrictness
import LeafCondition.PhaseNewWeights
import LeafCondition.OneBoundaryUpper

/-! # The initial kernel update: new kernels and retained marginal

For the initial phase at \(D=I\), the new local kernel of a component
`J` of `T[I \ D']` is the marginal of the initial root law on the roots
`Rset J`.  With these kernels the new phase law at `D'` has the same joint
marginal on \((X_{D'}, W_{I\setminus D'})\) as the initial phase law.
-/

namespace LeafCondition

namespace LeafRootedTree

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (rt : LeafRootedTree V)

/-- The new local kernel for a component `J` after the initial step. -/
noncomputable def initialNewKernel (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hn : 0 < B.n) :
    (J : Finset V) → RootKernel (U := U) rt J :=
  fun J => rt.newRootKernelMarginal B hpos hn rt.I J (rt.initialKernel B hn)

lemma condProb_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) :
    LeafCondition.condProb p s t ≤ 1 := by
  unfold LeafCondition.condProb
  by_cases hs : p.prob s = 0
  · simp [hs]
  · have hs0 : 0 < p.prob s :=
      lt_of_le_of_ne (p.prob_nonneg s) (Ne.symm hs)
    rw [div_le_one hs0]
    exact p.prob_mono (Finset.inter_subset_left)

/-- The new local weight after the initial step: the conditional probability
of the event `H` given the full local data, under the initial phase law. -/
noncomputable def initialNewWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U)) : rt.PhaseWeights U :=
  fun J xJ wJ xB => if hJ : J ∈ rt.components D' then
    LeafCondition.condProb (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
      (rt.localEventFull hJ xJ wJ xB) H
  else 0

lemma initialNewWeight_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB := by
  classical
  unfold initialNewWeight
  by_cases hJ : J ∈ rt.components D'
  · simp [hJ, LeafCondition.condProb_nonneg]
  · simp [hJ]

lemma initialNewWeight_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB ≤ 1 := by
  classical
  unfold initialNewWeight
  by_cases hJ : J ∈ rt.components D'
  · simp only [dif_pos hJ]
    exact condProb_le_one _ _ _
  · simp [hJ]

lemma initialNewWeight_support
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (H : Finset (rt.Sample U)) (hH : H ⊆ rt.initialAcceptanceEvent B)
    {J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (hposw : 0 < rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB) :
    rt.IsLocalEmbedding B xJ wJ xB := by
  classical
  let p := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let E := rt.localEventFull hJ xJ wJ xB
  have hp : 0 < p.prob (E ∩ H) / p.prob E := by
    simpa only [initialNewWeight, dif_pos hJ, p, E, LeafCondition.condProb] using hposw
  have hprob_pos : 0 < p.prob (E ∩ H) := by
    by_contra hle
    push_neg at hle
    have hzero : p.prob (E ∩ H) = 0 :=
      le_antisymm hle (p.prob_nonneg _)
    rw [hzero, zero_div] at hp
    exact lt_irrefl _ hp
  have hne : (E ∩ H).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : p.prob (E ∩ H) = 0 := by simp [FinProb.prob, hne]
    linarith
  obtain ⟨ω, hω⟩ := hne
  have hωE : ω ∈ E := (Finset.mem_inter.mp hω).1
  have hωH : ω ∈ H := (Finset.mem_inter.mp hω).2
  have hωE' : ω ∈ rt.localEvent hJ wJ xB ∧ rt.localX hJ ω = xJ := by
    simpa only [E, localEventFull, Finset.mem_filter, Finset.mem_univ, true_and] using hωE
  have hωEv : ω ∈ rt.localEvent hJ wJ xB := hωE'.1
  have hωX : rt.localX hJ ω = xJ := hωE'.2
  have hωEv' := hωEv
  simp only [localEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hωEv'
  have hωW : rt.localW J ω = wJ := hωEv'.1
  have hωB : rt.localB J ω = xB := hωEv'.2
  have hGood : IsGood rt.G rt.colour B ∅ (rt.fullMap ω) :=
    (rt.mem_initialAcceptanceEvent B ω).mp (hH hωH)
  have hloc := rt.isLocalEmbedding_of_isGood (B := B) (J := J)
    (rt.component_subset_I hJ) ω hGood
  have hloc' : rt.IsLocalEmbedding B (rt.localX hJ ω) (rt.localW J ω)
      (rt.localB J ω) := hloc
  rw [hωX, hωW, hωB] at hloc'
  exact hloc'

noncomputable def initialLocalAtomExpectation
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) {J : Finset V}
    (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) : ℝ :=
  p'.condExpect (rt.localEvent hJ wJ xB)
    (fun ω => rt.initialNewWeight B hpos hE hn D' H J
      (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
      (if rt.localX hJ ω v = a then 1 else 0))

lemma initialLocalAtomExpectation_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) {J : Finset V}
    (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    0 ≤ rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB v a := by
  classical
  unfold initialLocalAtomExpectation
  apply condExpect_nonneg
  intro ω
  refine mul_nonneg ?_ ?_
  · exact rt.initialNewWeight_nonneg B hpos hE hn D' H J
      (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)
  · split_ifs <;> norm_num

noncomputable def initialLocalT
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) {J : Finset V}
    (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) : ℝ :=
  Finset.sup' (Finset.univ : Finset (↥J × U))
    (by
      have hUpos : 0 < Fintype.card U := by
        simpa [BipartiteHost.n] using hn
      haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
      obtain ⟨v, hv⟩ := rt.component_nonempty hJ
      haveI : Nonempty ↥J := ⟨⟨v, hv⟩⟩
      exact Finset.univ_nonempty)
    (fun p => rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB p.1 p.2)

lemma initialLocalT_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) {J : Finset V}
    (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB := by
  classical
  unfold initialLocalT
  have hUpos : 0 < Fintype.card U := by
    simpa [BipartiteHost.n] using hn
  haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
  obtain ⟨v, hv⟩ := rt.component_nonempty hJ
  haveI : Nonempty ↥J := ⟨⟨v, hv⟩⟩
  obtain ⟨p, -⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (↥J × U)).Nonempty)
  have hle := Finset.le_sup' (s := Finset.univ)
    (f := fun p : ↥J × U =>
      rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB p.1 p.2)
    (b := p) (by simp)
  exact le_trans (rt.initialLocalAtomExpectation_nonneg B hpos hE hn D' H p' hJ wJ xB p.1 p.2) hle

noncomputable def initialNewWeightTrunc
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ) : rt.PhaseWeights U :=
  fun J xJ wJ xB => if hJ : J ∈ rt.components D' then
    rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB *
      (if rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB ≤ δ' then 1 else 0)
  else 0

lemma initialNewWeightTrunc_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    0 ≤ rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J xJ wJ xB := by
  classical
  unfold initialNewWeightTrunc
  by_cases hJ : J ∈ rt.components D'
  · simp only [dif_pos hJ]
    exact mul_nonneg
      (rt.initialNewWeight_nonneg B hpos hE hn D' H J xJ wJ xB)
      (by split_ifs <;> norm_num)
  · simp [hJ]

lemma initialNewWeightTrunc_le_one
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    (J : Finset V) (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U)
    (xB : ↥(rt.Bset J) → U) :
    rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J xJ wJ xB ≤ 1 := by
  classical
  unfold initialNewWeightTrunc
  by_cases hJ : J ∈ rt.components D'
  · simp only [dif_pos hJ]
    have h1 := rt.initialNewWeight_le_one B hpos hE hn D' H J xJ wJ xB
    have h2 : (if rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB ≤ δ'
        then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    calc
      rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB *
          (if rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB ≤ δ' then 1 else 0)
          ≤ 1 * 1 := by
            exact mul_le_mul h1 h2 (by split_ifs <;> norm_num) zero_le_one
      _ = 1 := by norm_num
  · simp [hJ]

lemma initialNewWeightTrunc_support
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (H : Finset (rt.Sample U)) (hH : H ⊆ rt.initialAcceptanceEvent B)
    (p' : FinProb (rt.Sample U)) (δ' : ℝ)
    {J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (hposw : 0 < rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J xJ wJ xB) :
    rt.IsLocalEmbedding B xJ wJ xB := by
  classical
  have hwpos : 0 < rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB := by
    unfold initialNewWeightTrunc at hposw
    rw [dif_pos hJ] at hposw
    by_contra hw
    have hwle : rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB ≤ 0 :=
      le_of_not_gt hw
    have hnn : 0 ≤ (if rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB ≤ δ'
        then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hprod : rt.initialNewWeight B hpos hE hn D' H J xJ wJ xB *
        (if rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB ≤ δ' then 1 else 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hwle hnn
    linarith
  exact rt.initialNewWeight_support B hpos hE hn D' hD' H hH hJ xJ wJ xB hwpos

set_option maxHeartbeats 2000000 in
lemma initialPhase_marginal_retained
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) :
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).map
        (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D') ω.2)) =
      (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).map
        (fun ω : rt.Sample U => (ω.1, rt.restrictRset (rt.I \ D') ω.2)) := by
  classical
  let p : FinProb (↥rt.I → U) := rt.innerLaw B hpos hE
  let F : rt.Sample U → (↥rt.I → U) × (↥(rt.Rset (rt.I \ D')) → U) :=
    fun ω => (ω.1, rt.restrictRset (rt.I \ D') ω.2)
  have hroot : ∀ x : ↥rt.I → U,
      (rt.rootLaw B hpos rt.I (rt.initialKernel B hn) x).map
          (rt.restrictRset (rt.I \ D')) =
        (rt.rootLaw B hpos D' (rt.initialNewKernel B hpos hn) x).map
          (rt.restrictRset (rt.I \ D')) := by
    intro x
    exact rt.rootLaw_map_restrictRset_eq_updated B hpos hn hD' hDR
      (rt.initialKernel B hn) x
  have hmap : ∀ x : ↥rt.I → U,
      ((rt.rootLaw B hpos rt.I (rt.initialKernel B hn) x).map
          (fun w => (x, w))).map F =
        ((rt.rootLaw B hpos D' (rt.initialNewKernel B hpos hn) x).map
          (fun w => (x, w))).map F := by
    intro x
    rw [FinProb.map_map, FinProb.map_map]
    calc
      (rt.rootLaw B hpos rt.I (rt.initialKernel B hn) x).map
          (fun w => F (x, w))
          = ((rt.rootLaw B hpos rt.I (rt.initialKernel B hn) x).map
              (rt.restrictRset (rt.I \ D'))).map
              (fun w' => (x, w')) := by
            rw [FinProb.map_map]
            rfl
      _ = ((rt.rootLaw B hpos D' (rt.initialNewKernel B hpos hn) x).map
              (rt.restrictRset (rt.I \ D'))).map
              (fun w' => (x, w')) := by
            rw [hroot x]
      _ = (rt.rootLaw B hpos D' (rt.initialNewKernel B hpos hn) x).map
              (fun w => F (x, w)) := by
            rw [FinProb.map_map]
            rfl
  change (p.bind (fun x => (rt.rootLaw B hpos rt.I (rt.initialKernel B hn) x).map
      (fun w => (x, w)))).map F =
    (p.bind (fun x => (rt.rootLaw B hpos D' (rt.initialNewKernel B hpos hn) x).map
      (fun w => (x, w)))).map F
  rw [FinProb.map_bind, FinProb.map_bind]
  apply FinProb.bind_congr
  intro x
  exact hmap x

lemma localEventFull_eq_coordFiber
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.localEventFull hJ xJ wJ xB =
      coordFiber (rt.localCoordSample hJ) (xJ, wJ, xB) := by
  ext ω
  simp [localEventFull, localEvent, coordFiber, localCoordSample]
  tauto

set_option maxHeartbeats 4000000 in
lemma initialLocalCoord_marginal_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J : Finset V} (hJ : J ∈ rt.components D') :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).map
        (rt.localCoordSample hJ) =
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).map
        (rt.localCoordSample hJ) := by
  classical
  let K' := rt.initialNewKernel B hpos hn
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' K'
  let Φ : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D')) → U) →
      (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun q => (rt.restrictX q.1 J (rt.component_subset_I hJ),
      fun r => q.2 ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff hJ) r.2⟩,
      rt.restrictB q.1 J)
  have hcomp : rt.localCoordSample hJ = fun ω : rt.Sample U =>
      Φ (ω.1, rt.restrictRset (rt.I \ D') ω.2) := by
    funext ω
    simp only [localCoordSample, Φ]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext r
    rfl
  have hret := rt.initialPhase_marginal_retained B hpos hE hn D' hD' hDR
  calc
    pD.map (rt.localCoordSample hJ)
        = pD.map (fun ω : rt.Sample U =>
            Φ (ω.1, rt.restrictRset (rt.I \ D') ω.2)) := by rw [hcomp]
    _ = (pD.map (fun ω : rt.Sample U =>
            (ω.1, rt.restrictRset (rt.I \ D') ω.2))).map Φ := by
          rw [FinProb.map_map]
          rfl
    _ = (pI.map (fun ω : rt.Sample U =>
            (ω.1, rt.restrictRset (rt.I \ D') ω.2))).map Φ := by
          rw [hret]
    _ = pI.map (rt.localCoordSample hJ) := by
          rw [hcomp, FinProb.map_map]
          rfl

set_option maxHeartbeats 10000000 in
lemma initialNewWeight_condExpect_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).condExpect
        (rt.localEvent hJ wJ xB)
        (fun ω => rt.initialNewWeight B hpos hE hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = LeafCondition.condProb
          (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          (rt.localEvent hJ wJ xB) H := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let Sβ : Finset ((↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => c.2.1 = wJ ∧ c.2.2 = xB)
  have hC : pD.map (rt.localCoordSample hJ) =
      pI.map (rt.localCoordSample hJ) :=
    rt.initialLocalCoord_marginal_eq B hpos hE hn D' hD' hDR hJ
  have h := condExpect_two_law_fiber_identity (p := pI) (p' := pD)
    (C := rt.localCoordSample hJ) (C' := rt.localCoordSample hJ) hC H Sβ Finset.univ
  have hcoord : coordPreimage (rt.localCoordSample hJ) Sβ =
      rt.localEvent hJ wJ xB := by
    rw [rt.localEvent_eq_coordPreimage hJ wJ xB]
  have hfun : (fun ω : rt.Sample U =>
        rt.initialNewWeight B hpos hE hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = (fun ω : rt.Sample U =>
          LeafCondition.condProb pI
            (coordFiber (rt.localCoordSample hJ) (rt.localCoordSample hJ ω)) H) := by
    funext ω
    unfold initialNewWeight
    rw [dif_pos hJ]
    have hfib := rt.localEventFull_eq_coordFiber hJ (rt.localX hJ ω)
      (rt.localW J ω) (rt.localB J ω)
    rw [hfib]
    rfl
  have h' : pD.condExpect (rt.localEvent hJ wJ xB)
        (fun ω : rt.Sample U =>
          LeafCondition.condProb pI
            (coordFiber (rt.localCoordSample hJ) (rt.localCoordSample hJ ω)) H) =
      LeafCondition.condProb pI (rt.localEvent hJ wJ xB) H := by
    have h1 := h
    rw [hcoord] at h1
    have huniv : coordPreimage (rt.localCoordSample hJ) (Finset.univ : Finset _) =
        (Finset.univ : Finset (rt.Sample U)) := by
      ext ω
      simp [coordPreimage]
    rw [huniv, Finset.inter_univ] at h1
    simpa only [Finset.mem_univ, if_true, mul_one] using h1
  rw [hfun]
  exact h'

set_option maxHeartbeats 10000000 in
lemma initialNewWeight_subatom_projection
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).condExpect
        (rt.localEvent hJ wJ xB)
        (fun ω => rt.initialNewWeight B hpos hE hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
      = LeafCondition.condProb
          (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          (rt.localEvent hJ wJ xB)
          (H ∩ Finset.univ.filter (fun ω : rt.Sample U => rt.localX hJ ω v = a)) := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let Sβ : Finset ((↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => c.2.1 = wJ ∧ c.2.2 = xB)
  let Aβ : Finset ((↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => c.1 v = a)
  have hC : pD.map (rt.localCoordSample hJ) =
      pI.map (rt.localCoordSample hJ) :=
    rt.initialLocalCoord_marginal_eq B hpos hE hn D' hD' hDR hJ
  have h := condExpect_two_law_fiber_identity (p := pI) (p' := pD)
    (C := rt.localCoordSample hJ) (C' := rt.localCoordSample hJ) hC H Sβ Aβ
  have hcoord : coordPreimage (rt.localCoordSample hJ) Sβ =
      rt.localEvent hJ wJ xB := by
    rw [rt.localEvent_eq_coordPreimage hJ wJ xB]
  have hcoord2 : coordPreimage (rt.localCoordSample hJ) Aβ =
      Finset.univ.filter (fun ω : rt.Sample U => rt.localX hJ ω v = a) := by
    rw [rt.eventLocalX_eq_coordPreimage hJ v a]
  have hfun : (fun ω : rt.Sample U =>
        rt.initialNewWeight B hpos hE hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
      = (fun ω : rt.Sample U =>
          LeafCondition.condProb pI
            (coordFiber (rt.localCoordSample hJ) (rt.localCoordSample hJ ω)) H *
          (if rt.localCoordSample hJ ω ∈ Aβ then 1 else 0)) := by
    funext ω
    unfold initialNewWeight
    rw [dif_pos hJ]
    have hfib := rt.localEventFull_eq_coordFiber hJ (rt.localX hJ ω)
      (rt.localW J ω) (rt.localB J ω)
    rw [hfib]
    change LeafCondition.condProb pI
        (coordFiber (rt.localCoordSample hJ)
          (rt.localX hJ ω, rt.localW J ω, rt.localB J ω)) H *
        (if rt.localX hJ ω v = a then 1 else 0) =
      LeafCondition.condProb pI
        (coordFiber (rt.localCoordSample hJ)
          (rt.localX hJ ω, rt.localW J ω, rt.localB J ω)) H *
        (if (rt.localX hJ ω, rt.localW J ω, rt.localB J ω) ∈ Aβ then 1 else 0)
    by_cases hx : rt.localX hJ ω v = a
    · have hmem : (rt.localX hJ ω, rt.localW J ω, rt.localB J ω) ∈ Aβ := by
        change (rt.localX hJ ω, rt.localW J ω, rt.localB J ω) ∈
          (Finset.univ : Finset ((↥J → U) × (↥(rt.Rset J) → U) ×
            (↥(rt.Bset J) → U))).filter (fun c => c.1 v = a)
        simp [hx]
      simp [hx, hmem]
    · have hmem : (rt.localX hJ ω, rt.localW J ω, rt.localB J ω) ∉ Aβ := by
        intro hmem
        apply hx
        change (rt.localX hJ ω, rt.localW J ω, rt.localB J ω) ∈
          (Finset.univ : Finset ((↥J → U) × (↥(rt.Rset J) → U) ×
            (↥(rt.Bset J) → U))).filter (fun c => c.1 v = a) at hmem
        simpa using hmem
      simp [hx, hmem]
  rw [hfun]
  rw [hcoord, hcoord2] at h
  exact h

set_option maxHeartbeats 10000000 in
lemma initialNewWeightTrunc_atomBound
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (H : Finset (rt.Sample U))
    (p' : FinProb (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) (δ' : ℝ) (hδ' : 0 ≤ δ') :
    p'.condExpect (rt.localEvent hJ wJ xB)
        (fun ω => rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
      ≤ δ' := by
  classical
  let s := rt.localEvent hJ wJ xB
  let t := rt.initialLocalT B hpos hE hn D' H p' hJ wJ xB
  let c : ℝ := if t ≤ δ' then 1 else 0
  have hcongr : ∀ ω ∈ s,
      rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)
      = c * (rt.initialNewWeight B hpos hE hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) := by
    intro ω hω
    have hω' := hω
    simp only [s, localEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω'
    have hW := hω'.1
    have hB := hω'.2
    unfold initialNewWeightTrunc
    rw [dif_pos hJ, hW, hB]
    simp only [t, c]
    ring
  have hce : p'.condExpect s (fun ω =>
        rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0))
      = c * rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB v a := by
    calc
      p'.condExpect s (fun ω =>
          rt.initialNewWeightTrunc B hpos hE hn D' H p' δ' J
            (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0))
          = p'.condExpect s (fun ω => c *
              (rt.initialNewWeight B hpos hE hn D' H J
                (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
              (if rt.localX hJ ω v = a then 1 else 0))) :=
            FinProb.condExpect_congr_on p' s hcongr
      _ = c * p'.condExpect s (fun ω =>
              rt.initialNewWeight B hpos hE hn D' H J
                (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
              (if rt.localX hJ ω v = a then 1 else 0)) :=
            FinProb.condExpect_smul p' s c _
      _ = c * rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB v a := rfl
  by_cases ht : t ≤ δ'
  · have hc : c = 1 := by simp [c, ht]
    rw [hce, hc, one_mul]
    have hle : rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB v a ≤ t := by
      exact Finset.le_sup' (s := Finset.univ)
        (f := fun p : ↥J × U =>
          rt.initialLocalAtomExpectation B hpos hE hn D' H p' hJ wJ xB p.1 p.2)
        (b := (v, a)) (by simp)
    exact le_trans hle ht
  · have hc : c = 0 := by simp [c, ht]
    rw [hce, hc, zero_mul]
    exact hδ'

set_option maxHeartbeats 4000000 in
theorem initialNewPhase_isPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (H : Finset (rt.Sample U)) (hH : H ⊆ rt.initialAcceptanceEvent B)
    (δ' a c0' : ℝ) (hδ' : 0 < δ') (ha : 0 < a) (hc0' : 0 < c0')
    (hprob : c0' ≤
      (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).prob
        (rt.phaseEvent B hpos hE D' hD' (rt.initialNewKernel B hpos hn)
          (rt.initialNewWeightTrunc B hpos hE hn D' H
            (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ')
          a)) :
    rt.IsPhase B hpos hE D' hD' (rt.initialNewKernel B hpos hn)
      (rt.initialNewWeightTrunc B hpos hE hn D' H
        (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ')
      δ' a c0' := by
  classical
  let K' := rt.initialNewKernel B hpos hn
  let p' := rt.innerPhaseLaw B hpos hE D' K'
  let h' := rt.initialNewWeightTrunc B hpos hE hn D' H p' δ'
  refine ⟨ha, hc0', le_of_lt hδ', ?_, ?_, ?_⟩
  · intro J hJ xJ wJ xB
    refine ⟨?_, ?_, ?_⟩
    · exact rt.initialNewWeightTrunc_nonneg B hpos hE hn D' H p' δ' J xJ wJ xB
    · exact rt.initialNewWeightTrunc_le_one B hpos hE hn D' H p' δ' J xJ wJ xB
    · intro hposw
      exact rt.initialNewWeightTrunc_support B hpos hE hn D' hD' H hH p' δ'
        hJ xJ wJ xB hposw
  · intro J hJ wJ xB _ v a
    exact rt.initialNewWeightTrunc_atomBound B hpos hE hn D' H p' hJ wJ xB
      v a δ' (le_of_lt hδ')
  · exact hprob

set_option maxHeartbeats 6000000 in
lemma initialNewWeightTrunc_condExpect_eq_of_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) (δ' : ℝ)
    (ht : rt.initialLocalT B hpos hE hn D' H
        (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
        hJ wJ xB ≤ δ') :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).condExpect
        (rt.localEvent hJ wJ xB)
        (fun ω => rt.initialNewWeightTrunc B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
      = LeafCondition.condProb
          (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          (rt.localEvent hJ wJ xB) H := by
  classical
  let s := rt.localEvent hJ wJ xB
  have hcongr : ∀ ω ∈ s,
      rt.initialNewWeightTrunc B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)
        = rt.initialNewWeight B hpos hE hn D' H J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) := by
    intro ω hω
    have hω' := hω
    simp only [s, localEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω'
    have hW := hω'.1
    have hB := hω'.2
    unfold initialNewWeightTrunc
    rw [dif_pos hJ, hW, hB]
    simp [ht]
  calc
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).condExpect
        s (fun ω => rt.initialNewWeightTrunc B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ' J
          (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))
        = (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).condExpect
            s (fun ω => rt.initialNewWeight B hpos hE hn D' H J
              (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) :=
          FinProb.condExpect_congr_on _ s hcongr
    _ = LeafCondition.condProb (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          s H := by
        simpa only [s] using rt.initialNewWeight_condExpect_eq B hpos hE hn D' hD' hDR
          H hJ wJ xB

lemma initialNewWeightTrunc_phaseMean_eq_of_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) (δ' : ℝ)
    (ht : rt.initialLocalT B hpos hE hn D' H
        (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
        hJ wJ xB ≤ δ') :
    rt.phaseMean B hpos hE D' (rt.initialNewKernel B hpos hn)
        (rt.initialNewWeightTrunc B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ')
        hJ wJ xB
      = LeafCondition.condProb
          (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          (rt.localEvent hJ wJ xB) H :=
  rt.initialNewWeightTrunc_condExpect_eq_of_le B hpos hE hn D' hD' hDR H
    hJ wJ xB δ' ht

set_option maxHeartbeats 6000000 in
lemma prob_inter_condProb_fiber_lt_le {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (p : FinProb α) (H : Finset α) (W : α → ι)
    (a : ℝ) (ha : 0 ≤ a) :
    p.prob (H ∩ Finset.univ.filter (fun ω : α =>
      LeafCondition.condProb p (Finset.univ.filter (fun x : α => W x = W ω)) H < a)) ≤ a := by
  classical
  let fiber : ι → Finset α := fun i => Finset.univ.filter (fun x : α => W x = i)
  let BETA : Finset α := H ∩ Finset.univ.filter (fun ω : α =>
      LeafCondition.condProb p (fiber (W ω)) H < a)
  have hfiber : ∀ i : ι, BETA ∩ fiber i =
      if LeafCondition.condProb p (fiber i) H < a then H ∩ fiber i else ∅ := by
    intro i
    by_cases hc : LeafCondition.condProb p (fiber i) H < a
    · rw [if_pos hc]
      ext ω
      by_cases hωi : ω ∈ fiber i
      · have hW : W ω = i := by
          simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] using hωi
        have hcond : LeafCondition.condProb p (fiber (W ω)) H < a ↔
            LeafCondition.condProb p (fiber i) H < a := by rw [hW]
        simp [BETA, hωi, hcond, hc]
      · have hnot : ω ∉ BETA ∩ fiber i := by simp [hωi]
        have hnot' : ω ∉ H ∩ fiber i := by simp [hωi]
        simp [hnot, hnot']
    · rw [if_neg hc]
      ext ω
      by_cases hωi : ω ∈ fiber i
      · have hW : W ω = i := by
          simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] using hωi
        have hcond : LeafCondition.condProb p (fiber (W ω)) H < a ↔
            LeafCondition.condProb p (fiber i) H < a := by rw [hW]
        have hnot : ω ∉ BETA := by
          intro hB
          have hB' : ω ∈ H ∩ Finset.univ.filter (fun ω : α =>
              LeafCondition.condProb p (fiber (W ω)) H < a) := hB
          rw [Finset.mem_inter] at hB'
          have hlt : LeafCondition.condProb p (fiber (W ω)) H < a := by
            have := hB'.2
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
          exact hc (hcond.mp hlt)
        have hnot' : ω ∉ BETA ∩ fiber i := by simp [hnot]
        simp [hnot']
      · have hnot' : ω ∉ BETA ∩ fiber i := by simp [hωi]
        simp [hnot']
  have hcalc : p.prob BETA =
      ∑ i : ι, p.prob (BETA ∩ fiber i) := by
    rw [prob_eq_sum_prob_fiber p BETA W]
  calc
    p.prob BETA = ∑ i : ι, p.prob (BETA ∩ fiber i) := hcalc
    _ = ∑ i : ι, if LeafCondition.condProb p (fiber i) H < a
          then p.prob (H ∩ fiber i) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hfiber i]
          by_cases hc : LeafCondition.condProb p (fiber i) H < a <;> simp [hc]
    _ ≤ ∑ i : ι, if LeafCondition.condProb p (fiber i) H < a
          then a * p.prob (fiber i) else 0 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hc : LeafCondition.condProb p (fiber i) H < a
          · simp only [hc, if_true]
            have hprob := prob_inter_eq_prob_mul_condProb p (fiber i) H
            have hinter : p.prob (H ∩ fiber i) =
                p.prob (fiber i) * LeafCondition.condProb p (fiber i) H := by
              rw [Finset.inter_comm]
              exact hprob
            rw [hinter]
            calc
              p.prob (fiber i) * LeafCondition.condProb p (fiber i) H
                  ≤ p.prob (fiber i) * a :=
                    mul_le_mul_of_nonneg_left (le_of_lt hc) (p.prob_nonneg _)
              _ = a * p.prob (fiber i) := by ring
          · simp [hc]
    _ ≤ ∑ i : ι, a * p.prob (fiber i) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hc : LeafCondition.condProb p (fiber i) H < a
          · simp [hc]
          · simp [hc]
            exact mul_nonneg ha (p.prob_nonneg _)
    _ = a * ∑ i : ι, p.prob (fiber i) := by rw [Finset.mul_sum]
    _ = a := by
          have hsum : ∑ i : ι, p.prob (fiber i) = 1 := by
            have h := prob_eq_sum_prob_fiber p (Finset.univ : Finset α) W
            have hR : ∑ i : ι, p.prob (fiber i) =
                ∑ i : ι, p.prob (Finset.univ ∩ fiber i) := by
              apply Finset.sum_congr rfl
              intro i _
              congr 1
              ext ω
              simp [fiber]
            rw [hR, ← h]
            simp
          rw [hsum, mul_one]

lemma initialLocalEvent_eq_fiber
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (c : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :
    rt.localEvent hJ c.1 c.2 =
      Finset.univ.filter (fun ω : rt.Sample U =>
        (rt.localW J ω, rt.localB J ω) = c) := by
  ext ω
  unfold localEvent
  simp [Prod.ext_iff]

set_option maxHeartbeats 4000000 in
lemma initial_beta_bad_prob_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (H : Finset (rt.Sample U)) (a : ℝ) (ha : 0 ≤ a) :
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
      (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
        LeafCondition.condProb
          (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)) H < a)) ≤ a := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  have h := prob_inter_condProb_fiber_lt_le pI H W a ha
  have hEq : (Finset.univ.filter (fun ω : rt.Sample U =>
        LeafCondition.condProb pI
          (Finset.univ.filter (fun x : rt.Sample U => W x = W ω)) H < a))
      = (Finset.univ.filter (fun ω : rt.Sample U =>
        LeafCondition.condProb pI
          (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)) H < a)) := by
    apply Finset.filter_congr
    intro ω _
    have hf := rt.initialLocalEvent_eq_fiber hJ (rt.localW J ω, rt.localB J ω)
    have hf' : Finset.univ.filter (fun x : rt.Sample U => W x = W ω) =
        rt.localEvent hJ (rt.localW J ω) (rt.localB J ω) := by
      rw [← hf]
    rw [hf']
  rw [hEq] at h
  exact h

lemma initial_H_phaseCoords_injective
    (B : BipartiteHost U) (D' : Finset V) (hD' : D' ⊆ rt.I)
    (H : Finset (rt.Sample U)) (hH : H ⊆ rt.initialAcceptanceEvent B) :
    ∀ ω ∈ H, Function.Injective (rt.phaseCoords D' hD' ω) := by
  intro ω hω
  have hGood := (rt.mem_initialAcceptanceEvent B ω).mp (hH hω)
  have hGE : rt.IsGlobalEmbedding B ω := ⟨hGood.1, hGood.2.1⟩
  exact IsGlobalEmbedding.phaseCoords_injective rt B hGE hD'

noncomputable def initialGoodEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (H : Finset (rt.Sample U)) (δ' a : ℝ) : Finset (rt.Sample U) := by
  classical
  exact Finset.univ.filter (fun ω : rt.Sample U =>
    Function.Injective (rt.phaseCoords D' hD' ω) ∧
    ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      rt.initialLocalT B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
          hJ (rt.localW J ω) (rt.localB J ω) ≤ δ' ∧
      a ≤ LeafCondition.condProb
          (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
          (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)) H)

set_option maxHeartbeats 4000000 in
lemma initialGoodEvent_subset_phaseEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U)) (δ' a : ℝ) :
    rt.initialGoodEvent B hpos hE hn D' hD' H δ' a ⊆
      rt.phaseEvent B hpos hE D' hD' (rt.initialNewKernel B hpos hn)
        (rt.initialNewWeightTrunc B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ')
        a := by
  intro ω hω
  simp only [initialGoodEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  obtain ⟨hinj, hgood⟩ := hω
  unfold phaseEvent
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold phaseEventPred
  refine ⟨hinj, ?_⟩
  intro J hJ
  have ht := (hgood J hJ).1
  have hβ := (hgood J hJ).2
  rw [rt.initialNewWeightTrunc_phaseMean_eq_of_le B hpos hE hn D' hD' hDR H hJ
      (rt.localW J ω) (rt.localB J ω) δ' ht]
  exact hβ

set_option maxHeartbeats 4000000 in
lemma initialPhase_map_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).map
        (rt.phaseCoords D' hD') =
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).map
        (rt.phaseCoords D' hD') := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let Ψ : (↥rt.I → U) × (↥(rt.Rset (rt.I \ D')) → U) →
      (↥D' ⊕ ↥(rt.Rset (rt.I \ D')) → U) :=
    fun q => Sum.elim (fun d : ↥D' => q.1 ⟨d.1, hD' d.2⟩) (fun r => q.2 r)
  have hcomp : rt.phaseCoords D' hD' = fun ω : rt.Sample U =>
      Ψ (ω.1, rt.restrictRset (rt.I \ D') ω.2) := by
    funext ω
    funext x
    cases x with
    | inl d => rfl
    | inr r => rfl
  have hret := rt.initialPhase_marginal_retained B hpos hE hn D' hD' hDR
  calc
    pD.map (rt.phaseCoords D' hD')
        = pD.map (fun ω : rt.Sample U =>
            Ψ (ω.1, rt.restrictRset (rt.I \ D') ω.2)) := by rw [hcomp]
    _ = (pD.map (fun ω : rt.Sample U =>
            (ω.1, rt.restrictRset (rt.I \ D') ω.2))).map Ψ := by
          rw [FinProb.map_map]
          rfl
    _ = (pI.map (fun ω : rt.Sample U =>
            (ω.1, rt.restrictRset (rt.I \ D') ω.2))).map Ψ := by
          rw [← hret]
    _ = pI.map (rt.phaseCoords D' hD') := by
          rw [hcomp, FinProb.map_map]
          rfl

set_option maxHeartbeats 8000000 in
lemma initialGoodEvent_prob_eq_newPhase
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U)) (δ' a : ℝ) :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).prob
        (rt.initialGoodEvent B hpos hE hn D' hD' H δ' a) =
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (rt.initialGoodEvent B hpos hE hn D' hD' H δ' a) := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let Rtype := (↥D' ⊕ ↥(rt.Rset (rt.I \ D')) → U)
  let wFrom : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Rtype → (↥(rt.Rset J) → U) :=
    fun J hJ c => fun r : ↥(rt.Rset J) =>
      c (Sum.inr ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff hJ) r.2⟩)
  let xFrom : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Rtype → (↥(rt.Bset J) → U) :=
    fun J hJ c => fun b : ↥(rt.Bset J) =>
      c (Sum.inl ⟨b.1, rt.component_Bset_subset_D hJ b.2⟩)
  let P : Rtype → Prop := fun c =>
    Function.Injective c ∧
      ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
        rt.initialLocalT B hpos hE hn D' H
            (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
            hJ (wFrom J hJ c) (xFrom J hJ c) ≤ δ' ∧
          a ≤ LeafCondition.condProb pI
            (rt.localEvent hJ (wFrom J hJ c) (xFrom J hJ c)) H
  let S : Finset Rtype := Finset.univ.filter P
  have hw : ∀ (ω : rt.Sample U) (J : Finset V) (hJ : J ∈ rt.components D'),
      wFrom J hJ (rt.phaseCoords D' hD' ω) = rt.localW J ω := by
    intro ω J hJ
    funext r
    change ω.2 ⟨r.1, _⟩ = ω.2 ⟨r.1, _⟩
    exact congrArg (fun x : ↥rt.R => ω.2 x) (Subtype.ext rfl)
  have hx : ∀ (ω : rt.Sample U) (J : Finset V) (hJ : J ∈ rt.components D'),
      xFrom J hJ (rt.phaseCoords D' hD' ω) = rt.localB J ω := by
    intro ω J hJ
    funext b
    change ω.1 ⟨b.1, _⟩ = ω.1 ⟨b.1, _⟩
    exact congrArg (fun x : ↥rt.I => ω.1 x) (Subtype.ext rfl)
  have hev : rt.initialGoodEvent B hpos hE hn D' hD' H δ' a =
      Finset.univ.filter (fun ω : rt.Sample U =>
        rt.phaseCoords D' hD' ω ∈ S) := by
    ext ω
    unfold initialGoodEvent
    dsimp only [S, P]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨h.1, fun J hJ => ?_⟩
      have hJ' := h.2 J hJ
      simpa only [hw ω J hJ, hx ω J hJ] using hJ'
    · intro h
      refine ⟨h.1, fun J hJ => ?_⟩
      have hJ' := h.2 J hJ
      simpa only [hw ω J hJ, hx ω J hJ] using hJ'
  rw [hev]
  rw [FinProb.prob_preimage_eq_map_prob pD (rt.phaseCoords D' hD') S,
    FinProb.prob_preimage_eq_map_prob pI (rt.phaseCoords D' hD') S]
  exact congrArg (fun q => q.prob S)
    (rt.initialPhase_map_phaseCoords_eq B hpos hE hn D' hD' hDR)

set_option maxHeartbeats 10000000 in
theorem initialGoodEvent_prob_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (H : Finset (rt.Sample U)) (c1 η δ' a : ℝ)
    (hc1pos : 0 < c1)
    (hHge : c1 ≤
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob H)
    (hHinj : ∀ ω ∈ H, Function.Injective (rt.phaseCoords D' hD' ω))
    (hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          rt.initialLocalT B hpos hE hn D' H
            (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
            hJ (rt.localW J ω) (rt.localB J ω) > δ')) ≤
        (Fintype.card ↥J : ℝ) * η / δ')
    (hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          LeafCondition.condProb
            (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
            (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)) H < a)) ≤ a)
    (hSmall : ∑ J ∈ rt.components D',
      ((Fintype.card ↥J : ℝ) * η / δ' + a) ≤ c1 / 2) :
    c1 / 2 ≤
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (rt.initialGoodEvent B hpos hE hn D' hD' H δ' a) := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let tBad : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.Sample U) :=
    fun J hJ => Finset.univ.filter (fun ω : rt.Sample U =>
      rt.initialLocalT B hpos hE hn D' H
        (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
        hJ (rt.localW J ω) (rt.localB J ω) > δ')
  let βBad : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.Sample U) :=
    fun J hJ => Finset.univ.filter (fun ω : rt.Sample U =>
      LeafCondition.condProb pI (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)) H < a)
  let badH : (J : Finset V) → (hJ : J ∈ rt.components D') →
      Finset (rt.Sample U) := fun J hJ => tBad J hJ ∪ βBad J hJ
  let bad : Finset V → Finset (rt.Sample U) :=
    fun J => if hJ : J ∈ rt.components D' then badH J hJ else ∅
  let good := rt.initialGoodEvent B hpos hE hn D' hD' H δ' a
  have hsub : H \ good ⊆ (rt.components D').biUnion (fun J => H ∩ bad J) := by
    intro ω hω
    rw [Finset.mem_sdiff] at hω
    obtain ⟨hωH, hωnotgood⟩ := hω
    by_contra hnotmem
    have hgood : ω ∈ good := by
      unfold good initialGoodEvent
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hHinj ω hωH, fun J hJ => ?_⟩
      have hnotmemJ : ω ∉ bad J := by
        intro hmem
        apply hnotmem
        rw [Finset.mem_biUnion]
        exact ⟨J, hJ, Finset.mem_inter.mpr ⟨hωH, hmem⟩⟩
      have hbadH : ω ∉ badH J hJ := by
        rw [show bad J = badH J hJ from dif_pos hJ] at hnotmemJ
        exact hnotmemJ
      have hnotT : ω ∉ tBad J hJ := fun hm =>
        hbadH (Finset.mem_union.mpr (Or.inl hm))
      have hnotB : ω ∉ βBad J hJ := fun hm =>
        hbadH (Finset.mem_union.mpr (Or.inr hm))
      refine ⟨?_, ?_⟩
      · by_contra hnot
        apply hnotT
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
      · by_contra hnot
        apply hnotB
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩
    exact hωnotgood hgood
  have hsingle : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      pI.prob (H ∩ bad J) ≤ (Fintype.card ↥J : ℝ) * η / δ' + a := by
    intro J hJ
    rw [show bad J = badH J hJ from dif_pos hJ]
    calc
      pI.prob (H ∩ badH J hJ)
          ≤ pI.prob ((H ∩ tBad J hJ) ∪ (H ∩ βBad J hJ)) := by
            apply pI.prob_mono
            intro ω hω
            rw [Finset.mem_inter, Finset.mem_union] at hω
            obtain ⟨hH, hωbad⟩ := hω
            rw [Finset.mem_union]
            rcases hωbad with h | h
            · left
              exact Finset.mem_inter.mpr ⟨hH, h⟩
            · right
              exact Finset.mem_inter.mpr ⟨hH, h⟩
      _ ≤ pI.prob (H ∩ tBad J hJ) + pI.prob (H ∩ βBad J hJ) :=
            prob_union_le pI _ _
      _ ≤ (Fintype.card ↥J : ℝ) * η / δ' + a := by
            apply add_le_add
            · exact le_trans (pI.prob_mono (Finset.inter_subset_right))
                (hTbound J hJ)
            · exact hβbound J hJ
  have hlost : pI.prob (H \ good) ≤ c1 / 2 := by
    calc
      pI.prob (H \ good)
          ≤ pI.prob ((rt.components D').biUnion (fun J => H ∩ bad J)) :=
            pI.prob_mono hsub
      _ ≤ ∑ J ∈ rt.components D', pI.prob (H ∩ bad J) :=
            prob_biUnion_le pI (rt.components D') (fun J => H ∩ bad J)
      _ ≤ ∑ J ∈ rt.components D',
            ((Fintype.card ↥J : ℝ) * η / δ' + a) := by
            apply Finset.sum_le_sum
            intro J hJ
            exact hsingle J hJ
      _ ≤ c1 / 2 := hSmall
  have hgoodH : c1 / 2 ≤ pI.prob (H ∩ good) := by
    have hsplit := FinProb.prob_inter_add_prob_sdiff pI H good
    linarith
  have hgood : c1 / 2 ≤ pI.prob good :=
    le_trans hgoodH (pI.prob_mono (Finset.inter_subset_right))
  exact hgood

noncomputable def initialCondAtom
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (H : Finset (rt.Sample U))
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) : ℝ :=
  LeafCondition.condProb
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn))
    (rt.localEvent hJ wJ xB)
    (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
      rt.localX hJ ω v = a))

lemma initialLocalAtomExpectation_eq_condAtom
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) (a : U) :
    rt.initialLocalAtomExpectation B hpos hE hn D' H
        (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
        hJ wJ xB v a
      = rt.initialCondAtom B hpos hE hn hJ H wJ xB v a := by
  classical
  simpa only [initialLocalAtomExpectation, initialCondAtom] using
    rt.initialNewWeight_subatom_projection B hpos hE hn D' hD' hDR H
      hJ wJ xB v a

lemma exists_argmax_initialCondAtom
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) :
    ∃ a : U, ∀ a' : U,
      rt.initialCondAtom B hpos hE hn hJ H wJ xB v a' ≤
        rt.initialCondAtom B hpos hE hn hJ H wJ xB v a := by
  classical
  have hUpos : 0 < Fintype.card U := by
    simpa [BipartiteHost.n] using hn
  haveI : Nonempty U := Fintype.card_pos_iff.mp hUpos
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset U)
    (fun a : U => rt.initialCondAtom B hpos hE hn hJ H wJ xB v a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => hmax a' (Finset.mem_univ a')⟩

noncomputable def initialArgmaxCond
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (v : ↥J) : U :=
  (rt.exists_argmax_initialCondAtom B hpos hE hn D' hD' hDR H
    hJ wJ xB v).choose

noncomputable def initialLocalCondAtomMaxSum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) : ℝ :=
  ∑ v : ↥J,
    rt.initialCondAtom B hpos hE hn hJ H wJ xB v
      (rt.initialArgmaxCond B hpos hE hn D' hD' hDR H
        hJ wJ xB v)

set_option maxHeartbeats 4000000 in
lemma initialLocalT_le_condAtomMaxSum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D')
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    rt.initialLocalT B hpos hE hn D' H
        (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
        hJ wJ xB
      ≤ rt.initialLocalCondAtomMaxSum B hpos hE hn D' hD' hDR H hJ wJ xB := by
  classical
  unfold initialLocalT
  apply Finset.sup'_le
  intro p _
  have hAtom := rt.initialLocalAtomExpectation_eq_condAtom B hpos hE hn D' hD' hDR
    H hJ wJ xB p.1 p.2
  rw [hAtom]
  have hmax := (rt.exists_argmax_initialCondAtom B hpos hE hn D' hD' hDR H
    hJ wJ xB p.1).choose_spec p.2
  refine le_trans hmax ?_
  have hnonneg : ∀ v : ↥J, 0 ≤
      rt.initialCondAtom B hpos hE hn hJ H wJ xB v
        (rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ wJ xB v) := by
    intro v
    exact LeafCondition.condProb_nonneg _ _ _
  exact Finset.single_le_sum
    (s := Finset.univ)
    (f := fun v : ↥J =>
      rt.initialCondAtom B hpos hE hn hJ H wJ xB v
        (rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ wJ xB v))
    (fun v _ => hnonneg v) (Finset.mem_univ p.1)

lemma initialLocalWXB_marginal_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J : Finset V} (hJ : J ∈ rt.components D') :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).map
        (fun ω : rt.Sample U => (rt.localW J ω, rt.localB J ω)) =
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).map
        (fun ω : rt.Sample U => (rt.localW J ω, rt.localB J ω)) := by
  classical
  let C : rt.Sample U → (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    rt.localCoordSample hJ
  let proj : (↥J → U) × (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) →
      (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun c => (c.2.1, c.2.2)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  have hfun : proj ∘ C = (fun ω : rt.Sample U =>
      (rt.localW J ω, rt.localB J ω)) := by
    funext ω
    rfl
  have hcoord := rt.initialLocalCoord_marginal_eq B hpos hE hn D' hD' hDR hJ
  calc
    pD.map (fun ω : rt.Sample U => (rt.localW J ω, rt.localB J ω))
        = pD.map (proj ∘ C) := by rw [hfun]
    _ = (pD.map C).map proj := by rw [FinProb.map_map]
    _ = (pI.map C).map proj := by rw [hcoord]
    _ = pI.map (proj ∘ C) := by rw [FinProb.map_map]
    _ = pI.map (fun ω : rt.Sample U => (rt.localW J ω, rt.localB J ω)) := by
          rw [hfun]

set_option maxHeartbeats 8000000 in
lemma initial_expect_condProb_eq_prob
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    {D' J : Finset V} (hJ : J ∈ rt.components D')
    (H : Finset (rt.Sample U)) (v : ↥J)
    (aFun : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → U) :
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).expect
        (fun ω => rt.initialCondAtom B hpos hE hn hJ H
          (rt.localW J ω) (rt.localB J ω) v
          (aFun (rt.localW J ω, rt.localB J ω)))
      = (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = aFun (rt.localW J ω, rt.localB J ω))) := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let F : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun c => rt.initialCondAtom B hpos hE hn hJ H c.1 c.2 v (aFun c)
  let E : Finset (rt.Sample U) :=
    H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
      rt.localX hJ ω v = aFun (W ω))
  have hL := FinProb.expect_eq_sum_fiber pI W F
  change pI.expect (fun ω => F (W ω)) = pI.prob E
  calc
    pI.expect (fun ω => F (W ω))
        = ∑ c : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
            pI.prob (Finset.univ.filter (fun ω : rt.Sample U => W ω = c)) * F c := hL
    _ = ∑ c : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          pI.prob (rt.localEvent hJ c.1 c.2) *
            LeafCondition.condProb pI (rt.localEvent hJ c.1 c.2)
              (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
                rt.localX hJ ω v = aFun c)) := by
          apply Finset.sum_congr rfl
          intro c _
          have hfib := rt.initialLocalEvent_eq_fiber hJ c
          have hfiber : Finset.univ.filter (fun ω : rt.Sample U => W ω = c) =
              rt.localEvent hJ c.1 c.2 := by
            rw [← hfib]
          rw [hfiber]
          rfl
    _ = ∑ c : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          pI.prob ((H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
              rt.localX hJ ω v = aFun c)) ∩ rt.localEvent hJ c.1 c.2) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [← prob_inter_eq_prob_mul_condProb pI (rt.localEvent hJ c.1 c.2)
            (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
              rt.localX hJ ω v = aFun c))]
          rw [Finset.inter_comm (rt.localEvent hJ c.1 c.2)]
    _ = ∑ c : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U),
          pI.prob (E ∩ Finset.univ.filter (fun ω : rt.Sample U => W ω = c)) := by
          apply Finset.sum_congr rfl
          intro c _
          have hfib := rt.initialLocalEvent_eq_fiber hJ c
          have hfiber : Finset.univ.filter (fun ω : rt.Sample U => W ω = c) =
              rt.localEvent hJ c.1 c.2 := by
            rw [← hfib]
          rw [hfiber]
          congr 1
          rw [hfib]
          ext ω
          simp only [E, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hW : W ω = c
          · simp [hW]
          · have hpair : (rt.localW J ω, rt.localB J ω) ≠ c := fun hp => hW hp
            simp [hpair]
    _ = pI.prob E :=
          (prob_eq_sum_prob_fiber pI E W).symm

set_option maxHeartbeats 10000000 in
lemma initialLocalT_expect_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D') (η : ℝ)
    (hUnsel : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = q ω.2)) ≤ η)
    (hArg : ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ ω ∈ H,
      q ω.2 = rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
        (rt.localW J ω) (rt.localB J ω) v) :
    (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).expect
        (fun ω => rt.initialLocalT B hpos hE hn D' H
          (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) hJ
          (rt.localW J ω) (rt.localB J ω))
      ≤ (Fintype.card ↥J : ℝ) * η := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let F : (v : ↥J) → rt.Sample U → ℝ := fun v ω =>
    rt.initialCondAtom B hpos hE hn hJ H (rt.localW J ω) (rt.localB J ω) v
      (rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
        (rt.localW J ω) (rt.localB J ω) v)
  have hmono : pD.expect (fun ω =>
        rt.initialLocalT B hpos hE hn D' H pD hJ
          (rt.localW J ω) (rt.localB J ω))
      ≤ pD.expect (fun ω => ∑ v : ↥J, F v ω) := by
    apply FinProb.expect_mono
    intro ω
    exact rt.initialLocalT_le_condAtomMaxSum B hpos hE hn D' hD' hDR H hJ _ _
  have hsumexp : pD.expect (fun ω => ∑ v : ↥J, F v ω) =
      ∑ v : ↥J, pD.expect (fun ω => F v ω) := by
    unfold FinProb.expect
    calc
      (∑ ω : rt.Sample U, pD.mass ω * (∑ v : ↥J, F v ω))
          = ∑ ω : rt.Sample U, ∑ v : ↥J, pD.mass ω * F v ω := by
              apply Finset.sum_congr rfl
              intro ω _
              rw [Finset.mul_sum]
      _ = ∑ v : ↥J, ∑ ω : rt.Sample U, pD.mass ω * F v ω := Finset.sum_comm
  have hsingle : ∀ v : ↥J, pD.expect (fun ω => F v ω) ≤ η := by
    intro v
    obtain ⟨q, hq⟩ := hArg v
    let G : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ := fun c =>
      rt.initialCondAtom B hpos hE hn hJ H c.1 c.2 v
        (rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ c.1 c.2 v)
    have hF : (fun ω => F v ω) = (fun ω => G (W ω)) := by
      funext ω
      rfl
    have hmap := rt.initialLocalWXB_marginal_eq B hpos hE hn D' hD' hDR hJ
    have hexp : pD.expect (fun ω => G (W ω)) = pI.expect (fun ω => G (W ω)) := by
      calc
        pD.expect (fun ω => G (W ω)) = (pD.map W).expect G :=
          (FinProb.expect_map pD W G).symm
        _ = (pI.map W).expect G := by rw [hmap]
        _ = pI.expect (fun ω => G (W ω)) := FinProb.expect_map pI W G
    have htower := rt.initial_expect_condProb_eq_prob B hpos hE hn hJ H v
      (fun c => rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ c.1 c.2 v)
    have hset : (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
            (rt.localW J ω) (rt.localB J ω) v))
        = (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = q ω.2)) := by
      ext ω
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hH, hX⟩
        exact ⟨hH, hX.trans (hq ω hH).symm⟩
      · rintro ⟨hH, hX⟩
        exact ⟨hH, hX.trans (hq ω hH)⟩
    calc
      pD.expect (fun ω => F v ω) = pI.expect (fun ω => G (W ω)) := by
        rw [hF]
        exact hexp
      _ = pI.prob (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
            rt.localX hJ ω v = rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
              (rt.localW J ω) (rt.localB J ω) v)) := htower
      _ = pI.prob (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
            rt.localX hJ ω v = q ω.2)) := by rw [hset]
      _ ≤ η := hUnsel v q
  calc
    pD.expect (fun ω => rt.initialLocalT B hpos hE hn D' H pD hJ
          (rt.localW J ω) (rt.localB J ω))
        ≤ pD.expect (fun ω => ∑ v : ↥J, F v ω) := hmono
    _ = ∑ v : ↥J, pD.expect (fun ω => F v ω) := hsumexp
    _ ≤ ∑ v : ↥J, η := Finset.sum_le_sum (fun v _ => hsingle v)
    _ = (Fintype.card ↥J : ℝ) * η := by
          simp [Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 8000000 in
lemma initialLocalT_bad_prob_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    {J : Finset V} (hJ : J ∈ rt.components D') (η δ' : ℝ) (hδ' : 0 < δ')
    (hUnsel : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = q ω.2)) ≤ η)
    (hArg : ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ ω ∈ H,
      q ω.2 = rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
        (rt.localW J ω) (rt.localB J ω) v) :
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          rt.initialLocalT B hpos hE hn D' H
            (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn))
            hJ (rt.localW J ω) (rt.localB J ω) > δ'))
      ≤ (Fintype.card ↥J : ℝ) * η / δ' := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  let W : rt.Sample U → (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) :=
    fun ω => (rt.localW J ω, rt.localB J ω)
  let t : (↥(rt.Rset J) → U) × (↥(rt.Bset J) → U) → ℝ :=
    fun c => rt.initialLocalT B hpos hE hn D' H pD hJ c.1 c.2
  let S : Finset ((↥(rt.Rset J) → U) × (↥(rt.Bset J) → U)) :=
    Finset.univ.filter (fun c => t c > δ')
  have hpre : ∀ p : FinProb (rt.Sample U),
      p.prob (Finset.univ.filter (fun ω : rt.Sample U => t (W ω) > δ')) =
        (p.map W).prob S := by
    intro p
    have hset : Finset.univ.filter (fun ω : rt.Sample U => t (W ω) > δ') =
        Finset.univ.filter (fun ω : rt.Sample U => W ω ∈ S) := by
      ext ω
      simp [S]
    rw [hset]
    exact FinProb.prob_preimage_eq_map_prob p W S
  have hmap := rt.initialLocalWXB_marginal_eq B hpos hE hn D' hD' hDR hJ
  have hprob_eq : pI.prob (Finset.univ.filter (fun ω : rt.Sample U =>
        t (W ω) > δ')) =
      pD.prob (Finset.univ.filter (fun ω : rt.Sample U => t (W ω) > δ')) := by
    rw [hpre pI, hpre pD]
    rw [hmap]
  have hnonneg : ∀ ω : rt.Sample U, 0 ≤ t (W ω) := by
    intro ω
    exact rt.initialLocalT_nonneg B hpos hE hn D' H pD hJ
      (rt.localW J ω) (rt.localB J ω)
  have hmarkov := FinProb.prob_gt_le_expect_div pD
    (f := fun ω => t (W ω)) hnonneg hδ'
  have hsub : Finset.univ.filter (fun ω : rt.Sample U => t (W ω) > δ') ⊆
      Finset.univ.filter (fun ω : rt.Sample U => δ' ≤ t (W ω)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    linarith
  have hexp := rt.initialLocalT_expect_le B hpos hE hn D' hD' hDR H hJ η
    hUnsel hArg
  calc
    pI.prob (Finset.univ.filter (fun ω : rt.Sample U =>
        rt.initialLocalT B hpos hE hn D' H pD hJ
          (rt.localW J ω) (rt.localB J ω) > δ'))
        = pI.prob (Finset.univ.filter (fun ω : rt.Sample U => t (W ω) > δ')) := rfl
    _ = pD.prob (Finset.univ.filter (fun ω : rt.Sample U => t (W ω) > δ')) := hprob_eq
    _ ≤ pD.prob (Finset.univ.filter (fun ω : rt.Sample U => δ' ≤ t (W ω))) :=
          pD.prob_mono hsub
    _ ≤ pD.expect (fun ω => t (W ω)) / δ' := hmarkov
    _ ≤ ((Fintype.card ↥J : ℝ) * η) / δ' :=
          div_le_div_of_nonneg_right hexp (le_of_lt hδ')
    _ = (Fintype.card ↥J : ℝ) * η / δ' := rfl

set_option maxHeartbeats 6000000 in
lemma initialLocalT_argmax_exists
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    (g : (↥rt.R → U) → (↥D' → U))
    (hHsub : H ⊆ LeafCondition.xAssignEvent rt D' hD' g)
    {J : Finset V} (hJ : J ∈ rt.components D') :
    ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ ω ∈ H,
      q ω.2 = rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
        (rt.localW J ω) (rt.localB J ω) v := by
  intro v
  let q : (↥rt.R → U) → U := fun W =>
    rt.initialArgmaxCond B hpos hE hn D' hD' hDR H hJ
      (rt.restrictW W J)
      (fun b : ↥(rt.Bset J) =>
        g W ⟨b.1, rt.component_Bset_subset_D hJ b.2⟩) v
  refine ⟨q, fun ω hω => ?_⟩
  have hx := hHsub hω
  simp only [LeafCondition.xAssignEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hgB : (fun b : ↥(rt.Bset J) =>
        g ω.2 ⟨b.1, rt.component_Bset_subset_D hJ b.2⟩) =
      rt.localB J ω := by
    funext b
    have h := congrFun hx ⟨b.1, rt.component_Bset_subset_D hJ b.2⟩
    rw [← h]
    exact congrArg (fun x : ↥rt.I => ω.1 x) (Subtype.ext rfl)
  dsimp only [q]
  rw [hgB]
  rfl

set_option maxHeartbeats 10000000 in
theorem initial_phaseEvent_prob_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G) (hn : 0 < B.n)
    (D' : Finset V) (hD' : D' ⊆ rt.I)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (H : Finset (rt.Sample U))
    (g : (↥rt.R → U) → (↥D' → U))
    (c1 η δ' a : ℝ) (hc1 : 0 < c1) (hδ' : 0 < δ') (ha : 0 < a)
    (hHsub : H ⊆ LeafCondition.xAssignEvent rt D' hD' g)
    (hHinit : H ⊆ rt.initialAcceptanceEvent B)
    (hHge : c1 ≤
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob H)
    (hUnsel : ∀ (J : Finset V) (hJ : J ∈ rt.components D')
      (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
        (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = q ω.2)) ≤ η)
    (hSmall : ∑ J ∈ rt.components D',
      ((Fintype.card ↥J : ℝ) * η / δ' + a) ≤ c1 / 2) :
    c1 / 2 ≤
      (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)).prob
        (rt.phaseEvent B hpos hE D' hD' (rt.initialNewKernel B hpos hn)
          (rt.initialNewWeightTrunc B hpos hE hn D' H
            (rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)) δ')
          a) := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)
  let pD := rt.innerPhaseLaw B hpos hE D' (rt.initialNewKernel B hpos hn)
  have hHinj := rt.initial_H_phaseCoords_injective B D' hD' H hHinit
  have hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      pI.prob (Finset.univ.filter (fun ω : rt.Sample U =>
        rt.initialLocalT B hpos hE hn D' H pD hJ
          (rt.localW J ω) (rt.localB J ω) > δ')) ≤
        (Fintype.card ↥J : ℝ) * η / δ' := by
    intro J hJ
    have hArg := rt.initialLocalT_argmax_exists B hpos hE hn D' hD' hDR H g hHsub hJ
    have hUnselJ : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
        pI.prob (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
          rt.localX hJ ω v = q ω.2)) ≤ η :=
      fun v q => hUnsel J hJ v q
    exact rt.initialLocalT_bad_prob_le B hpos hE hn D' hD' hDR H hJ η δ'
      hδ' hUnselJ hArg
  have hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      pI.prob (H ∩ Finset.univ.filter (fun ω : rt.Sample U =>
        LeafCondition.condProb pI (rt.localEvent hJ (rt.localW J ω) (rt.localB J ω)) H < a)) ≤ a := by
    intro J hJ
    exact rt.initial_beta_bad_prob_le B hpos hE hn hJ H a (le_of_lt ha)
  have hgoodI := rt.initialGoodEvent_prob_ge B hpos hE hn D' hD' H c1 η δ' a
    hc1 hHge hHinj hTbound hβbound hSmall
  have hgoodD := rt.initialGoodEvent_prob_eq_newPhase B hpos hE hn D' hD' hDR H δ' a
  have hsub := rt.initialGoodEvent_subset_phaseEvent B hpos hE hn D' hD' hDR H δ' a
  calc
    c1 / 2 ≤ pI.prob (rt.initialGoodEvent B hpos hE hn D' hD' H δ' a) := hgoodI
    _ = pD.prob (rt.initialGoodEvent B hpos hE hn D' hD' H δ' a) := hgoodD.symm
    _ ≤ pD.prob (rt.phaseEvent B hpos hE D' hD' (rt.initialNewKernel B hpos hn)
          (rt.initialNewWeightTrunc B hpos hE hn D' H pD δ') a) :=
        pD.prob_mono hsub

end LeafRootedTree

end LeafCondition
