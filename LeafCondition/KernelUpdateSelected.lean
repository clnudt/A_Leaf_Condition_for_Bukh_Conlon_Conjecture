import LeafCondition.KernelUpdate

/-!
# Kernel update: selected-pair variant

This file starts the selected-pair variant of Lemma 3.11.  It packages the
extended law at a fixed interior assignment and the corresponding new root
kernel as the marginal of the extended sample on the retained root set.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

/-- Reindex a product family by the fibers of a map. -/
noncomputable def piPartitionEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {X : ι → Type*} [∀ i, Fintype (X i)]
    (f : ι → κ) :
    (∀ i, X i) ≃ (∀ k, ∀ i : {i : ι // f i = k}, X i.1) where
  toFun x k i := x i.1
  invFun y i := y (f i) ⟨i, rfl⟩
  left_inv x := by
    funext i
    simp
  right_inv y := by
    funext k i
    rcases i with ⟨i, hi⟩
    subst hi
    rfl

/-- A bind over a product distribution can be reindexed by the fibers of a map
on the coordinates. -/
lemma pi_bind_partition {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {β : Type*} [Fintype β] [DecidableEq β]
    (p : ∀ i, FinProb (X i)) (f : ι → κ)
    (K : (∀ i, X i) → FinProb β) :
    (FinProb.pi p).bind K =
      (FinProb.pi (fun k => FinProb.pi (fun i : {i : ι // f i = k} => p i.1))).bind
        (fun y => K ((piPartitionEquiv (X := X) f).symm y)) := by
  classical
  let e := piPartitionEquiv (X := X) f
  have hmap : (FinProb.pi p).map e =
      FinProb.pi (fun k => FinProb.pi (fun i : {i : ι // f i = k} => p i.1)) :=
    LeafCondition.pi_partition (p := p) (f := f)
  have hbind := FinProb.bind_map_left (p := FinProb.pi p) (f := e)
    (K := fun y => K (e.symm y))
  have hcomp : (fun x : ∀ i, X i => K (e.symm (e x))) = K := by
    funext x
    rw [Equiv.symm_apply_apply]
  rw [hcomp] at hbind
  rw [← hbind, hmap]

lemma map_equiv_symm_map_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (p : FinProb β) :
    (p.map e.symm).map e = p := by
  rw [FinProb.map_map]
  have h : e ∘ e.symm = id := by
    funext x
    exact e.apply_symm_apply x
  rw [h, FinProb.map_id]

lemma map_equiv_map_equiv_symm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (p : FinProb α) :
    (p.map e).map e.symm = p := by
  rw [FinProb.map_map]
  have h : e.symm ∘ e = id := by
    funext x
    exact e.symm_apply_apply x
  rw [h, FinProb.map_id]

/-- A bind of a product distribution whose kernel depends only on a subset of
coordinates factors through the product over that subset. -/
lemma pi_bind_of_depends_on_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, FinProb (X i)) (P : ι → Prop) [DecidablePred P]
    {β : Type*} [Fintype β] [DecidableEq β]
    (default : ∀ i, X i)
    (K : (∀ i, X i) → FinProb β)
    (hK : ∀ x x', (∀ i, P i → x i = x' i) → K x = K x') :
    (FinProb.pi p).bind K =
      (FinProb.pi (fun s : {i : ι // P i} => p s.1)).bind
        (fun y => K (fun i => if h : P i then y ⟨i, h⟩ else default i)) := by
  classical
  apply FinProb.ext_mass
  funext b
  rw [FinProb.bind_apply, FinProb.bind_apply]
  let e := piSplitPred (X := X) P
  have hL : (∑ x : ∀ i, X i, (FinProb.pi p).mass x * (K x).mass b)
      = ∑ yz : (∀ i : {i : ι // P i}, X i.1) ×
          (∀ i : {i : ι // ¬ P i}, X i.1),
          (FinProb.pi p).mass (e.symm yz) * (K (e.symm yz)).mass b := by
    refine Fintype.sum_equiv e _ _ ?_
    intro x
    simp [e]
  rw [hL, Fintype.sum_prod_type]
  have hterm : ∀ y : (∀ i : {i : ι // P i}, X i.1),
      (∑ z : (∀ i : {i : ι // ¬ P i}, X i.1),
        (FinProb.pi p).mass (e.symm (y, z)) * (K (e.symm (y, z))).mass b)
      = (FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
        (K (fun i => if h : P i then y ⟨i, h⟩ else default i)).mass b := by
    intro y
    let yext : ∀ i, X i := fun i => if h : P i then y ⟨i, h⟩ else default i
    have hKext : ∀ z, K (e.symm (y, z)) = K yext := by
      intro z
      apply hK
      intro i hi
      simp [e, piSplitPred, yext, hi]
    have hsplit : ∀ z, (FinProb.pi p).mass (e.symm (y, z)) =
        (FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
          (FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).mass z :=
      fun z => pi_mass_piSplitPred p P y z
    simp_rw [hKext, hsplit]
    calc
      (∑ z : ∀ i : {i : ι // ¬ P i}, X i.1,
          ((FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
              (FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).mass z) *
            (K yext).mass b)
          = (∑ z : ∀ i : {i : ι // ¬ P i}, X i.1,
              (FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).mass z) *
              ((FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
                (K yext).mass b) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => ?_
              ring
      _ = 1 * ((FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
              (K yext).mass b) := by
              rw [(FinProb.pi (fun t : {i : ι // ¬ P i} => p t.1)).sum_mass]
      _ = (FinProb.pi (fun s : {i : ι // P i} => p s.1)).mass y *
              (K yext).mass b := by ring
  simp only [hterm]

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma componentRsetEquivRset_apply (D : Finset V)
    (f : ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (r : ↥(rt.Rset J.1)) :
    (rt.componentRsetEquivRset D f) J r =
      f ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff J.2) r.2⟩ := by
  rfl

lemma restrictRset_apply_of_subset {A B : Finset V} (h : B ⊆ A)
    (w : ↥rt.R → U) (r : ↥(rt.Rset B)) :
    rt.restrictRset A w ⟨r.1, rt.Rset_mono h r.2⟩ =
      rt.restrictRset B w r := by
  change w ⟨r.1, rt.Rset_subset_R A (rt.Rset_mono h r.2)⟩ =
    w ⟨r.1, rt.Rset_subset_R B r.2⟩
  congr 1

lemma restrictRset_blockEquiv_symm_eq_rootBlockFunEquiv_symm
    {D J : Finset V} (hJ : J ∈ rt.components D)
    (z : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :
    rt.restrictRset J ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z) =
      (rt.rootBlockFunEquiv (U := U) J).symm (z (Sum.inl ⟨J, hJ⟩)) := by
  classical
  apply (rt.rootBlockFunEquiv (U := U) J).injective
  rw [Equiv.apply_symm_apply]
  funext b
  change (rt.restrictRset J ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm z)) (rt.rootBlockEquiv J b) =
    z (Sum.inl ⟨J, hJ⟩) b
  change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm z)
      (⟨(rt.rootBlockEquiv J b).1,
        rt.Rset_subset_R J (rt.rootBlockEquiv J b).2⟩ : ↥rt.R) =
    z (Sum.inl ⟨J, hJ⟩) b
  have hroot : (⟨(rt.rootBlockEquiv J b).1,
      rt.Rset_subset_R J (rt.rootBlockEquiv J b).2⟩ : ↥rt.R) = b.1 := by
    apply Subtype.ext
    rfl
  have hmem0 : b.1 ∈ rt.rootBlockIndex D
      (LeafCondition.blockOf (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) b.1) :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) b.1
  rw [hroot, LeafCondition.blockEquiv_symm_apply]
  change z (LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) b.1) ⟨b.1, hmem0⟩ =
    z (Sum.inl ⟨J, hJ⟩) b
  generalize hb : LeafCondition.blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) b.1 = b0 at hmem0 ⊢
  have hmem : b.1 ∈ rt.rootBlockIndex D (Sum.inl ⟨J, hJ⟩) := by
    change b.1 ∈ rt.rootBlock J
    exact b.2
  have hblock : b0 = Sum.inl ⟨J, hJ⟩ :=
    hb.symm.trans (LeafCondition.eq_blockOf (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) hmem).symm
  subst hblock
  change z (Sum.inl ⟨J, hJ⟩) (⟨b.1, hmem⟩ : ↥(rt.rootBlock J)) =
    z (Sum.inl ⟨J, hJ⟩) b
  apply congrArg (z (Sum.inl ⟨J, hJ⟩))
  exact Subtype.ext rfl

set_option maxHeartbeats 1000000 in
lemma rootLaw_map_restrictRset_component_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    {D J : Finset V} (hJ : J ∈ rt.components D)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map (rt.restrictRset J) =
      K J (rt.restrictX x J (rt.component_subset_I hJ)) := by
  classical
  unfold rootLaw
  rw [FinProb.map_map]
  let e := rt.rootBlockFunEquiv (U := U) J
  have hmap : (rt.restrictRset J ∘ ⇑(LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm) =
      e.symm ∘ (fun z : (∀ b : rt.BlockIndex D,
        ↥(rt.rootBlockIndex D b) → U) => z (Sum.inl ⟨J, hJ⟩)) := by
    funext z
    exact rt.restrictRset_blockEquiv_symm_eq_rootBlockFunEquiv_symm hJ z
  rw [hmap]
  rw [← FinProb.map_map]
  change FinProb.map (⇑e.symm)
      (FinProb.map (fun z : (∀ b : rt.BlockIndex D,
        ↥(rt.rootBlockIndex D b) → U) => z (Sum.inl ⟨J, hJ⟩))
        (FinProb.pi (fun b => rt.blockDist B hpos D K x b))) = _
  have hpi := FinProb.pi_map_eval
    (p := fun b => rt.blockDist B hpos D K x b)
    (i := Sum.inl ⟨J, hJ⟩)
  rw [FinProb.map_inst_congr (fun a b => Fintype.decidablePiFintype a b)
    (fun a b => Classical.propDecidable (a = b))
    (fun z => z (Sum.inl ⟨J, hJ⟩))
    (FinProb.pi (fun b => rt.blockDist B hpos D K x b))]
  rw [hpi]
  change ((K J (rt.restrictX x J (rt.component_subset_I hJ))).map e).map e.symm =
    K J (rt.restrictX x J (rt.component_subset_I hJ))
  exact LeafCondition.map_equiv_symm_map_equiv e.symm
    (K J (rt.restrictX x J (rt.component_subset_I hJ)))

/-- The root record of an assembled extended sample does not depend on the
interior assignment `x`. -/
lemma assemble_rootRecord_eq {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) (x1 x2 : ↥rt.I → U) :
    (rt.assemble hU r1 r2 x1 g rdata).1.2 =
      (rt.assemble hU r1 r2 x2 g rdata).1.2 := by
  rfl

/-- The extended law at a fixed interior assignment `x`. -/
noncomputable def extendedKernelLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) :
    FinProb (rt.ExtSample U Uset yI) :=
  FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2)
    (fun g =>
      FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g))

lemma extendedLaw_eq_bind_extendedKernelLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn =
      (rt.innerLaw B hpos hE).bind
        (fun x => rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn x) := by
  rfl

/-- The `Rset J`-marginal of the fixed-`x` extended law. -/
noncomputable def newRootKernelMarginalSelected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (J : Finset V) :
    RootKernel (U := U) rt J :=
  fun xJ =>
    let x := rt.extendFromJ B hn J xJ
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
      (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)

/-- The complete kernel as a probability distribution on the two selected root
values. -/
noncomputable def completeKernelProb
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b)) :
    FinProb (U × U) where
  mass p := rt.completeKernel B hpos hE D K h hU uI yI huU hyB τ f b hF p.1 p.2
  nonneg p := rt.completeKernel_nonneg B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB f b hF p.1 p.2
  sum_eq_one := by
    classical
    rw [Fintype.sum_prod_type]
    exact rt.completeKernel_sum B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB f b hF

/-- The marginal of the resampling law on the two selected root values is the
complete kernel. -/
lemma resamplingLaw_map_snd
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b)) :
    (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b hF).map
        (fun rdata : rt.ResampleData U Uset yI => rdata.2) =
      rt.completeKernelProb B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB f b hF := by
  classical
  apply FinProb.ext_mass
  funext p
  rcases p with ⟨a1, a2⟩
  rw [FinProb.map_apply]
  change (∑ rdata : rt.ResampleData U Uset yI,
      if rdata.2 = (a1, a2) then
        (match rdata with
         | (none, b1, b2) =>
             rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF b1 b2
         | (some z', b1, b2) =>
             rt.Q B hpos hE D K h hU uI yI hyB τ f b z' b1 b2)
      else 0) = rt.completeKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp_rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [rt.completeKernel_eq]
  ring

/-- For a positive conditioning probability, the marginal of the extended
kernel on the two selected root values is the complete kernel. -/
lemma extendedKernel_map_snd
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))) :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map (fun rdata => rdata.2) =
      rt.completeKernelProb B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF := by
  classical
  unfold extendedKernel
  rw [dif_pos hF]
  exact rt.resamplingLaw_map_snd B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF

/-- The two selected roots' values in the assembled extended sample have the
complete kernel distribution. -/
lemma extendedKernel_map_selectedRoots
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))) :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g).map
        (fun rdata =>
          ((rt.assemble hU r1 r2 x g rdata).1.2
              ⟨r1.1, rt.Rset_subset_R D r1.2⟩,
            (rt.assemble hU r1 r2 x g rdata).1.2
              ⟨r2.1, rt.Rset_subset_R D r2.2⟩)) =
      rt.completeKernelProb B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF := by
  classical
  have hmap : (fun rdata : rt.ResampleData U Uset yI =>
      ((rt.assemble hU r1 r2 x g rdata).1.2
          ⟨r1.1, rt.Rset_subset_R D r1.2⟩,
        (rt.assemble hU r1 r2 x g rdata).1.2
          ⟨r2.1, rt.Rset_subset_R D r2.2⟩)) =
      (fun rdata => rdata.2) := by
    funext rdata
    rw [rt.assemble_selected_value_left hU r1 r2 x g rdata,
      rt.assemble_selected_value_right hU r1 r2 h12 x g rdata]
  rw [hmap]
  exact rt.extendedKernel_map_snd B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn x g hF

/-- If a selected root is not in `RootBlock J`, then the old block containing a
root of `Rset J` is not the selected singleton block. -/
lemma blockOf_ne_inr_of_not_mem_rootBlock {D J : Finset V} (r : ↥(rt.Rset D))
    (w : ↥(rt.Rset J))
    (hr : (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∉ rt.rootBlock J) :
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
        (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R) ≠ Sum.inr r := by
  intro hb
  let wRoot : ↥rt.R := ⟨w.1, rt.Rset_subset_R J w.2⟩
  have hmem : wRoot ∈ rt.rootBlockIndex D (Sum.inr r) := by
    rw [← hb]
    exact LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) wRoot
  have heq : wRoot = (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) :=
    (rt.mem_rootBlockIndex_inr D r wRoot).mp hmem
  have hJ : wRoot ∈ rt.rootBlock J := (rt.mem_rootBlock).mpr w.2
  rw [heq] at hJ
  exact hr hJ

/-- The fixed-`x` extended law, restricted to the roots in `Rset J`, depends
only on the old blocks outside the selected pair when the selected roots are
not in `RootBlock J`. -/
lemma extendedKernelLaw_map_restrictRset_of_selected_not_mem
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) (J : Finset V)
    (hr1 : (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) ∉ rt.rootBlock J)
    (hr2 : (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) ∉ rt.rootBlock J) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) =
      (rt.otherBlockLaw B hpos D K x r1 r2).map
        (fun g =>
          fun w : ↥(rt.Rset J) =>
            g ⟨LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
                  (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R),
                rt.blockOf_ne_inr_of_not_mem_rootBlock r1 w hr1,
                rt.blockOf_ne_inr_of_not_mem_rootBlock r2 w hr2⟩
              ⟨⟨w.1, rt.Rset_subset_R J w.2⟩, LeafCondition.mem_blockOf
                (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
                (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R)⟩) := by
  classical
  let f : rt.ExtSample U Uset yI → (↥(rt.Rset J) → U) :=
    fun s => rt.restrictRset J s.1.2
  let hr : ((b : rt.OtherBlockIndex D r1 r2) → ↥(rt.rootBlockIndex D b.1) → U) →
      (↥(rt.Rset J) → U) :=
    fun g w =>
      g ⟨LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
            (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R),
          rt.blockOf_ne_inr_of_not_mem_rootBlock r1 w hr1,
          rt.blockOf_ne_inr_of_not_mem_rootBlock r2 w hr2⟩
        ⟨⟨w.1, rt.Rset_subset_R J w.2⟩, LeafCondition.mem_blockOf
          (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
          (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R)⟩
  change (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x).map f = (rt.otherBlockLaw B hpos D K x r1 r2).map hr
  unfold extendedKernelLaw
  rw [FinProb.map_bind]
  have hcomp : ∀ g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U,
      (f ∘ fun rdata : rt.ResampleData U Uset yI => rt.assemble hU r1 r2 x g rdata) =
        fun _ => hr g := by
    intro g
    funext rdata w
    change (rt.assemble hU r1 r2 x g rdata).1.2
        (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R) = hr g w
    exact rt.assemble_root_apply hU r1 r2 x g rdata
      (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R)
      (rt.blockOf_ne_inr_of_not_mem_rootBlock r1 w hr1)
      (rt.blockOf_ne_inr_of_not_mem_rootBlock r2 w hr2)
  simp_rw [FinProb.map_map, hcomp]
  rw [FinProb.bind_map_const]

/-- Extend a family on the blocks other than `r1, r2` to all old blocks. -/
noncomputable def extendOtherBlock (B : BipartiteHost U) (hn : 0 < B.n)
    {D : Finset V} (r1 r2 : ↥(rt.Rset D))
    (y : ∀ b : rt.OtherBlockIndex D r1 r2,
      (↥(rt.rootBlockIndex D b.1) → U)) :
    ∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U) :=
  fun b =>
    if h : b = Sum.inr r1 ∨ b = Sum.inr r2 then
      fun _ => defaultU B hn
    else
      y ⟨b, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩

lemma extendOtherBlock_apply_of_ne (B : BipartiteHost U) (hn : 0 < B.n)
    {D : Finset V} (r1 r2 : ↥(rt.Rset D))
    (y : ∀ b : rt.OtherBlockIndex D r1 r2,
      (↥(rt.rootBlockIndex D b.1) → U))
    (b : rt.BlockIndex D) (hb1 : b ≠ Sum.inr r1) (hb2 : b ≠ Sum.inr r2) :
    rt.extendOtherBlock B hn r1 r2 y b = y ⟨b, hb1, hb2⟩ := by
  classical
  unfold extendOtherBlock
  have h : ¬ (b = Sum.inr r1 ∨ b = Sum.inr r2) := by
    intro h
    rcases h with h | h
    · exact hb1 h
    · exact hb2 h
  rw [dif_neg h]

/-- A block contained in `RootBlock J` is not the selected singleton block if
the selected root is not in `RootBlock J`. -/
lemma oldBlocksInComponentPred_ne_inr {D J : Finset V}
    (r : ↥(rt.Rset D))
    (b : {b : rt.BlockIndex D // rt.oldBlocksInComponentPred D J b})
    (hr : (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∉ rt.rootBlock J) :
    b.1 ≠ Sum.inr r := by
  intro hb
  have hmem : (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∈
      rt.rootBlockIndex D b.1 := by
    rw [hb]
    exact (rt.mem_rootBlockIndex_inr D r ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl
  have hR : (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) ∈ rt.rootBlock J :=
    (rt.mem_oldBlocksContainedIn D (rt.rootBlock J) b.1).mp b.2 _ hmem
  exact hr hR

/-- Outside the selected pair, the `otherBlockLaw` marginal on `Rset J` agrees
with the old phase root-law marginal. -/
lemma otherBlockLaw_map_restrictRset_eq_rootLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D) {J : Finset V} (hJ : J ∈ rt.components D')
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D))
    (hr1 : (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) ∉ rt.rootBlock J)
    (hr2 : (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) ∉ rt.rootBlock J) :
    (rt.otherBlockLaw B hpos D K x r1 r2).map
        (fun g =>
          fun w : ↥(rt.Rset J) =>
            g ⟨LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
                  (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R),
                rt.blockOf_ne_inr_of_not_mem_rootBlock r1 w hr1,
                rt.blockOf_ne_inr_of_not_mem_rootBlock r2 w hr2⟩
              ⟨⟨w.1, rt.Rset_subset_R J w.2⟩, LeafCondition.mem_blockOf
                (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
                (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R)⟩) =
      (rt.rootLaw B hpos D K x).map (rt.restrictRset J) := by
  classical
  let P : rt.BlockIndex D → Prop := fun b => b ≠ Sum.inr r1 ∧ b ≠ Sum.inr r2
  let gother : (∀ b : rt.OtherBlockIndex D r1 r2,
      (↥(rt.rootBlockIndex D b.1) → U)) → (↥(rt.Rset J) → U) :=
    fun y => rt.restrictRset J
      ((LeafCondition.blockEquiv (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)).symm
        (rt.extendOtherBlock B hn r1 r2 y))
  have hfun : (fun z : (∀ b : rt.BlockIndex D, (↥(rt.rootBlockIndex D b) → U)) =>
        rt.restrictRset J
          ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm z)) =
      (fun z => gother (fun b : rt.OtherBlockIndex D r1 r2 => z b.1)) := by
    funext z
    apply rt.restrict_blockEquiv_symm_congr_component hD' hJ
    intro b
    have hb1 : b.1 ≠ Sum.inr r1 := rt.oldBlocksInComponentPred_ne_inr r1 b hr1
    have hb2 : b.1 ≠ Sum.inr r2 := rt.oldBlocksInComponentPred_ne_inr r2 b hr2
    rw [rt.extendOtherBlock_apply_of_ne B hn r1 r2
      (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) b.1 hb1 hb2]
  rw [rt.rootLaw_map_restrictRset_eq B hpos (D := D) (J := J) K x]
  rw [hfun]
  have hpi := LeafCondition.pi_map_pred
    (p := fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)
    (P := fun b : rt.BlockIndex D => b ≠ Sum.inr r1 ∧ b ≠ Sum.inr r2)
    (g := gother)
  rw [hpi]
  have hg : gother = (fun g =>
      fun w : ↥(rt.Rset J) =>
        g ⟨LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
              (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R),
            rt.blockOf_ne_inr_of_not_mem_rootBlock r1 w hr1,
            rt.blockOf_ne_inr_of_not_mem_rootBlock r2 w hr2⟩
          ⟨⟨w.1, rt.Rset_subset_R J w.2⟩, LeafCondition.mem_blockOf
            (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
            (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R)⟩) := by
    funext y w
    change ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm
        (rt.extendOtherBlock B hn r1 r2 y))
        (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R) = _
    rw [LeafCondition.blockEquiv_symm_apply]
    rw [rt.extendOtherBlock_apply_of_ne B hn r1 r2 y
      (LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)
        (⟨w.1, rt.Rset_subset_R J w.2⟩ : ↥rt.R))
      (rt.blockOf_ne_inr_of_not_mem_rootBlock r1 w hr1)
      (rt.blockOf_ne_inr_of_not_mem_rootBlock r2 w hr2)]
  rw [hg]
  rfl

/-- Outside the selected pair, the selected-pair kernel coincides with the
no-selected-pair kernel. -/
lemma newRootKernelMarginalSelected_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (J : Finset V) (hJ : J ∈ rt.components D')
    (hr1 : (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) ∉ rt.rootBlock J)
    (hr2 : (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) ∉ rt.rootBlock J) :
    rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn J =
      rt.newRootKernelMarginal B hpos hn D J K := by
  classical
  funext xJ
  unfold newRootKernelMarginalSelected newRootKernelMarginal
  have hcomp := rt.extendedKernelLaw_map_restrictRset_of_selected_not_mem
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
    (rt.extendFromJ B hn J xJ) J hr1 hr2
  have hcomp2 := rt.otherBlockLaw_map_restrictRset_eq_rootLaw
    B hpos hn hD' hJ K (rt.extendFromJ B hn J xJ) r1 r2 hr1 hr2
  rw [hcomp, hcomp2]

/-- The restriction of an assembled root record to `Rset J` depends only on
the old blocks contained in `Rset J` and on the two selected root values. -/
lemma assemble_restrictRset_congr {D D' : Finset V} (hD' : D' ⊆ D)
    {J : Finset V} (hJ : J ∈ rt.components D')
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hagree : ∀ b : rt.OtherBlockIndex D r1 r2,
      (∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b.1 → w.1 ∈ rt.Rset J) →
        g1 b = g2 b)
    (x : ↥rt.I → U) (rdata1 rdata2 : rt.ResampleData U Uset yI)
    (ha1 : rdata1.2.1 = rdata2.2.1) (ha2 : rdata1.2.2 = rdata2.2.2) :
    rt.restrictRset J (rt.assemble hU r1 r2 x g1 rdata1).1.2 =
      rt.restrictRset J (rt.assemble hU r1 r2 x g2 rdata2).1.2 := by
  classical
  funext w
  let wRoot : ↥rt.R := ⟨w.1, rt.Rset_subset_R J w.2⟩
  change (rt.assemble hU r1 r2 x g1 rdata1).1.2 wRoot =
    (rt.assemble hU r1 r2 x g2 rdata2).1.2 wRoot
  by_cases h1 : wRoot = (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R)
  · rw [h1]
    rw [rt.assemble_selected_value_left hU r1 r2 x g1 rdata1,
      rt.assemble_selected_value_left hU r1 r2 x g2 rdata2]
    exact ha1
  · by_cases h2 : wRoot = (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R)
    · rw [h2]
      rw [rt.assemble_selected_value_right hU r1 r2 h12 x g1 rdata1,
        rt.assemble_selected_value_right hU r1 r2 h12 x g2 rdata2]
      exact ha2
    · let b := LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) wRoot
      have hb1 : b ≠ Sum.inr r1 := by
        intro hb
        have hmem : wRoot ∈ rt.rootBlockIndex D (Sum.inr r1) := by
          rw [← hb]
          exact LeafCondition.mem_blockOf (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) wRoot
        exact h1 ((rt.mem_rootBlockIndex_inr D r1 wRoot).mp hmem)
      have hb2 : b ≠ Sum.inr r2 := by
        intro hb
        have hmem : wRoot ∈ rt.rootBlockIndex D (Sum.inr r2) := by
          rw [← hb]
          exact LeafCondition.mem_blockOf (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) wRoot
        exact h2 ((rt.mem_rootBlockIndex_inr D r2 wRoot).mp hmem)
      have hsub : ∀ w' : ↥rt.R, w' ∈ rt.rootBlockIndex D b → w'.1 ∈ rt.Rset J := by
        intro w' hw'
        exact rt.oldBlock_subset_Rset_of_mem hD' hJ b
          (LeafCondition.mem_blockOf (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) wRoot) hw' w.2
      have hg := hagree ⟨b, hb1, hb2⟩ hsub
      rw [rt.assemble_root_apply hU r1 r2 x g1 rdata1 wRoot hb1 hb2,
        rt.assemble_root_apply hU r1 r2 x g2 rdata2 wRoot hb1 hb2]
      exact congrArg
        (fun f => f ⟨wRoot, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) wRoot⟩) hg

/-- The extended kernel depends only on `f = W_U` and `b = X_y`. -/
lemma extendedKernel_eq_of_fOf_eq_of_bOf_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {x1 x2 : ↥rt.I → U}
    {g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U}
    (hf : rt.fOf hU r1 r2 g1 = rt.fOf hU r1 r2 g2)
    (hb : rt.bOf hyB x1 = rt.bOf hyB x2) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x1 g1 =
      rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x2 g2 := by
  classical
  unfold extendedKernel
  simp only [hf, hb]

/-- If two old-block families agree on the blocks contained in `Rset J`, then
the corresponding extended-kernel images on `Rset J` agree. -/
lemma extendedKernel_map_restrictRset_congr_of_depends_on_Rset
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) {J : Finset V} (hJ : J ∈ rt.components D')
    (hUsubJ : Uset ⊆ J)
    (x : ↥rt.I → U)
    (g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hagree : ∀ b : rt.OtherBlockIndex D r1 r2,
      (∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b.1 → w.1 ∈ rt.Rset J) →
        g1 b = g2 b) :
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g1).map
        (fun rdata => rt.restrictRset J
          (rt.assemble hU r1 r2 x g1 rdata).1.2)
      =
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g2).map
        (fun rdata => rt.restrictRset J
          (rt.assemble hU r1 r2 x g2 rdata).1.2) := by
  classical
  have hPU : ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D (Sum.inl ⟨Uset, hU⟩) →
      w.1 ∈ rt.Rset J := by
    intro w hw
    have hwRsetU : w.1 ∈ rt.Rset Uset :=
      (rt.mem_rootBlockIndex_inl D ⟨Uset, hU⟩ w).mp hw
    exact rt.Rset_mono hUsubJ hwRsetU
  have hf : rt.fOf hU r1 r2 g1 = rt.fOf hU r1 r2 g2 := by
    unfold fOf
    rw [hagree (rt.oldBlockIdx hU r1 r2) hPU]
  have hkernel := rt.extendedKernel_eq_of_fOf_eq_of_bOf_eq B hpos hE D hDI
    K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
    (x1 := x) (x2 := x) (g1 := g1) (g2 := g2) hf rfl
  rw [hkernel]
  congr 1
  funext rdata
  exact rt.assemble_restrictRset_congr hD' hJ hU yI r1 r2 h12 g1 g2
    hagree x rdata rdata rfl rfl

set_option maxHeartbeats 2000000 in
/-- The selected-pair kernel marginal on `Rset J` depends only on the interior
values `x` restricted to `J`, when `J` contains the selected pair's parent
vertex and the old component `Uset`. -/
lemma extendedKernelLaw_map_restrictRset_eq_of_agree
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) {J : Finset V} (hJ : J ∈ rt.components D')
    (hyJ : yI.1 ∈ J) (hUsubJ : Uset ⊆ J)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (x1 x2 : ↥rt.I → U) (hxy : ∀ v : ↥rt.I, v.1 ∈ J → x1 v = x2 v) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x1).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)
      =
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x2).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) := by
  classical
  let P : rt.OtherBlockIndex D r1 r2 → Prop :=
    fun b => ∀ w : ↥rt.R, w ∈ rt.rootBlockIndex D b.1 → w.1 ∈ rt.Rset J
  let default : ∀ b : rt.OtherBlockIndex D r1 r2,
      ↥(rt.rootBlockIndex D b.1) → U := fun _ _ => defaultU B hn
  let Kx : (↥rt.I → U) →
      ((b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U) →
      FinProb (↥(rt.Rset J) → U) :=
    fun x g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).map
      (fun rdata => rt.restrictRset J
        (rt.assemble hU r1 r2 x g rdata).1.2)
  have hKx : ∀ (x : ↥rt.I → U)
      (g1 g2 : (b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U),
      (∀ b, P b → g1 b = g2 b) → Kx x g1 = Kx x g2 := by
    intro x g1 g2 hg
    exact rt.extendedKernel_map_restrictRset_congr_of_depends_on_Rset
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
      hD' hJ hUsubJ x g1 g2 hg
  have hmap : ∀ x : ↥rt.I → U,
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)
      = (rt.otherBlockLaw B hpos D K x r1 r2).bind (Kx x) := by
    intro x
    unfold extendedKernelLaw
    rw [FinProb.map_bind]
    simp_rw [FinProb.map_map]
    rfl
  have hfac : ∀ x : ↥rt.I → U,
      (rt.otherBlockLaw B hpos D K x r1 r2).bind (Kx x)
      = (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x b.1.1)).bind
        (fun y => Kx x (fun b => if h : P b then y ⟨b, h⟩ else default b)) := by
    intro x
    exact LeafCondition.pi_bind_of_depends_on_pred
      (p := fun b : rt.OtherBlockIndex D r1 r2 => rt.blockDist B hpos D K x b.1)
      (P := P) (default := default) (K := Kx x) (hKx x)
  have hinside :
      (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x1 b.1.1))
      = (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x2 b.1.1)) := by
    refine LeafCondition.pi_congr _ _ ?_
    intro b
    exact rt.blockDist_congr_on_J B hpos hD' hJ hDR K
      ⟨b.1.1, b.2⟩ x1 x2 hxy
  have hb : rt.bOf hyB x1 = rt.bOf hyB x2 := by
    unfold bOf
    exact hxy ⟨yI.1, rt.Bset_subset_I Uset hyB⟩ hyJ
  have hK_inside : ∀ y : (∀ b : {b : rt.OtherBlockIndex D r1 r2 // P b},
      ↥(rt.rootBlockIndex D b.1.1) → U),
      Kx x1 (fun b => if h : P b then y ⟨b, h⟩ else default b)
      = Kx x2 (fun b => if h : P b then y ⟨b, h⟩ else default b) := by
    intro y
    let g : (b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U :=
      fun b => if h : P b then y ⟨b, h⟩ else default b
    have hkernel : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x1 g
        = rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x2 g :=
      rt.extendedKernel_eq_of_fOf_eq_of_bOf_eq B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn (hf := rfl) hb
    change (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x1 g).map (fun rdata => rt.restrictRset J
        (rt.assemble hU r1 r2 x1 g rdata).1.2)
      = (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x2 g).map (fun rdata => rt.restrictRset J
        (rt.assemble hU r1 r2 x2 g rdata).1.2)
    rw [hkernel]
    congr 1
  calc
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x1).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)
        = (rt.otherBlockLaw B hpos D K x1 r1 r2).bind (Kx x1) := hmap x1
    _ = (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x1 b.1.1)).bind
        (fun y => Kx x1 (fun b => if h : P b then y ⟨b, h⟩ else default b)) :=
        hfac x1
    _ = (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x2 b.1.1)).bind
        (fun y => Kx x1 (fun b => if h : P b then y ⟨b, h⟩ else default b)) := by
        rw [hinside]
    _ = (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
          rt.blockDist B hpos D K x2 b.1.1)).bind
        (fun y => Kx x2 (fun b => if h : P b then y ⟨b, h⟩ else default b)) := by
        exact FinProb.bind_congr
          (FinProb.pi (fun b : {b : rt.OtherBlockIndex D r1 r2 // P b} =>
            rt.blockDist B hpos D K x2 b.1.1))
          (fun y => Kx x1 (fun b => if h : P b then y ⟨b, h⟩ else default b))
          (fun y => Kx x2 (fun b => if h : P b then y ⟨b, h⟩ else default b))
          (fun y => hK_inside y)
    _ = (rt.otherBlockLaw B hpos D K x2 r1 r2).bind (Kx x2) := (hfac x2).symm
    _ = (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x2).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) :=
        (hmap x2).symm

/-- The selected-pair kernel marginal at any `x` agreeing with `x_J` on `J`
equals the kernel value at `extendFromJ J x_J`. -/
lemma newRootKernelMarginalSelected_eq_map_of_agree
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) {J : Finset V} (hJ : J ∈ rt.components D')
    (hyJ : yI.1 ∈ J) (hUsubJ : Uset ⊆ J)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (xJ : ↥J → U) (x : ↥rt.I → U)
    (hxy : ∀ v : ↥rt.I, v.1 ∈ J → x v = rt.extendFromJ B hn J xJ v) :
    rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn J xJ
      = (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x).map
          (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) := by
  classical
  unfold newRootKernelMarginalSelected
  exact rt.extendedKernelLaw_map_restrictRset_eq_of_agree
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    hD' hJ hyJ hUsubJ hDR (rt.extendFromJ B hn J xJ) x
    (fun v hv => (hxy v hv).symm)

/-- Extending the restriction of `x` to `J` recovers `x` on `J`. -/
lemma extendFromJ_restrictX_of_mem (B : BipartiteHost U) (hn : 0 < B.n)
    {J : Finset V} (hJ : J ⊆ rt.I) (x : ↥rt.I → U) (v : ↥rt.I)
    (hv : v.1 ∈ J) :
    rt.extendFromJ B hn J (rt.restrictX x J hJ) v = x v := by
  unfold extendFromJ restrictX
  rw [dif_pos hv]

lemma restrictX_extendFromJ (B : BipartiteHost U) (hn : 0 < B.n)
    {J : Finset V} (xJ : ↥J → U) (hJ : J ⊆ rt.I) :
    rt.restrictX (rt.extendFromJ B hn J xJ) J hJ = xJ := by
  funext v
  change (rt.extendFromJ B hn J xJ) ⟨v.1, hJ v.2⟩ = xJ v
  unfold extendFromJ
  simp [v.2]

/-- The selected-pair kernel value at `x_J` is the extended-law marginal on
`Rset J` at any `x` restricting to `x_J` on `J`. -/
lemma extendedKernelLaw_map_restrictRset_eq_newRootKernelMarginalSelected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) {J : Finset V} (hJ : J ∈ rt.components D')
    (hyJ : yI.1 ∈ J) (hUsubJ : Uset ⊆ J)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)
      = rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn J
          (rt.restrictX x J (rt.component_subset_I hJ)) := by
  classical
  have hxy : ∀ v : ↥rt.I, v.1 ∈ J →
      x v = rt.extendFromJ B hn J
        (rt.restrictX x J (rt.component_subset_I hJ)) v := by
    intro v hv
    exact (rt.extendFromJ_restrictX_of_mem B hn (rt.component_subset_I hJ) x v hv).symm
  have h := rt.newRootKernelMarginalSelected_eq_map_of_agree
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    hD' hJ hyJ hUsubJ hDR (rt.restrictX x J (rt.component_subset_I hJ)) x hxy
  exact h.symm

/-- The selected-pair new phase kernel: use the selected-pair kernel on the
component containing the selected pair's parent, and the no-selected-pair
kernel elsewhere. -/
noncomputable def newRootKernelSelected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (D' : Finset V) (J : Finset V) :
    RootKernel (U := U) rt J :=
  fun xJ =>
    if yI.1 ∈ J then
      rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn J xJ
    else
      rt.newRootKernelMarginal B hpos hn D J K xJ

lemma newRootKernelSelected_eq_of_mem
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (D' J : Finset V)
    (hyJ : yI.1 ∈ J) :
    rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' J
      = rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn J := by
  funext xJ
  simp [newRootKernelSelected, hyJ]

lemma newRootKernelSelected_eq_of_not_mem
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (D' J : Finset V)
    (hyJ : yI.1 ∉ J) :
    rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' J
      = rt.newRootKernelMarginal B hpos hn D J K := by
  funext xJ
  simp [newRootKernelSelected, hyJ]

/-- The extended-law kernel viewed as a function of the full old block family;
the selected blocks are ignored. -/
noncomputable def fullBlockKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) :
    (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) →
      FinProb (rt.ExtSample U Uset yI) :=
  fun z =>
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x (fun b : rt.OtherBlockIndex D r1 r2 => z b.1)).map
      (fun rdata => rt.assemble hU r1 r2 x
        (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata)

lemma fullBlockKernel_eq_of_agree_on_other
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (z1 z2 : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (hzz : ∀ b : rt.OtherBlockIndex D r1 r2, z1 b.1 = z2 b.1) :
    rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x z1
      = rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x z2 := by
  classical
  simp only [fullBlockKernel]
  have hg : (fun b : rt.OtherBlockIndex D r1 r2 => z1 b.1) =
      (fun b : rt.OtherBlockIndex D r1 r2 => z2 b.1) := by
    funext b
    exact hzz b
  rw [hg]

/-- The extended law is the bind of the full old block product with a kernel
that ignores the selected blocks. -/
lemma fullBlockLaw_bind_eq_extendedKernelLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U) :
    (FinProb.pi (fun b : rt.BlockIndex D =>
        rt.blockDist B hpos D K x b)).bind
        (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x)
      = rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x := by
  classical
  let P : rt.BlockIndex D → Prop := fun b => b ≠ Sum.inr r1 ∧ b ≠ Sum.inr r2
  let default : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U :=
    fun _ _ => defaultU B hn
  have hfac := LeafCondition.pi_bind_of_depends_on_pred
    (p := fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)
    (P := P) (default := default)
    (K := rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x)
    (by
      intro z1 z2 hzz
      exact rt.fullBlockKernel_eq_of_agree_on_other B hpos hE D hDI K h δ τ c0
        hphase hU uI yI huU hyB r1 r2 hn x z1 z2 (fun b => hzz b.1 b.2))
  rw [hfac]
  change (rt.otherBlockLaw B hpos D K x r1 r2).bind
      (fun y => rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn x
        (fun b => if h : P b then y ⟨b, h⟩ else default b))
    = rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
  unfold extendedKernelLaw
  apply FinProb.bind_congr
  intro y
  simp only [fullBlockKernel]
  have hg : (fun b : rt.OtherBlockIndex D r1 r2 =>
      (if h : P b.1 then y ⟨b.1, h⟩ else default b.1)) = y := by
    funext b
    simp [P, b.2]
  rw [hg]

/-- The full old block family obtained by replacing the two selected blocks by
the resampled values and keeping the other blocks from `g`. -/
noncomputable def assembleFullBlock {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U :=
  fun b =>
    if h1 : b = Sum.inr r1 then
      h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1)
    else if h2 : b = Sum.inr r2 then
      h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2)
    else
      g ⟨b, h1, h2⟩

lemma assemble_rootRecord_eq_fullBlock {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.assemble hU r1 r2 x g rdata).1.2 =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm
        (LeafCondition.LeafRootedTree.assembleFullBlock (rt := rt) r1 r2 g rdata) := by
  rfl

/-- The restriction of an assembled sample to `Rset(I \ D')` equals the old
union assembly of the modified full block family. -/
lemma assemble_restrictRset_union_eq_oldBlockAssemble
    (B : BipartiteHost U) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D)
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.restrictRset (rt.I \ D') (rt.assemble hU r1 r2 x g rdata).1.2 =
      rt.oldBlockAssemble B hn D D'
        (fun b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} =>
          LeafCondition.LeafRootedTree.assembleFullBlock (rt := rt) r1 r2 g rdata b.1) := by
  classical
  rw [rt.assemble_rootRecord_eq_fullBlock hU r1 r2 x g rdata]
  unfold oldBlockAssemble
  have h := rt.restrict_blockEquiv_symm_congr_union hD'
    (z := LeafCondition.LeafRootedTree.assembleFullBlock (rt := rt) r1 r2 g rdata)
    (z' := rt.extendBlockSet B hn D
      (rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')))
      (fun b : {b : rt.BlockIndex D //
          b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))} =>
        LeafCondition.LeafRootedTree.assembleFullBlock (rt := rt) r1 r2 g rdata b.1))
    (by
      intro b hb
      unfold extendBlockSet
      rw [dif_pos hb])
  simpa [oldBlockAssemble] using h

/-- The assembled restriction factors over the components of `D'` using the
old component assemblies applied to the modified full block family. -/
lemma assemble_restrictRset_union_eq_components
    (B : BipartiteHost U) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D)
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.restrictRset (rt.I \ D') (rt.assemble hU r1 r2 x g rdata).1.2 =
      (rt.componentRsetEquivRset D').symm
        (fun J : ↥(rt.components D') =>
          rt.oldBlockAssembleJ B hn D J.1
            (fun b : {b : rt.BlockIndex D //
                rt.oldBlocksInComponentPred D J.1 b} =>
              LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt) r1 r2 g rdata b.1)) := by
  classical
  rw [rt.assemble_restrictRset_union_eq_oldBlockAssemble B hn hD' hU r1 r2 x g rdata]
  rw [rt.oldBlockAssemble_eq_components B hn hD']

/-- The restriction of an assembled sample to a single component `Rset J` is
the old component assembly of the modified old blocks inside `J`. -/
lemma assemble_restrictRset_eq_componentsJ
    (B : BipartiteHost U) (hn : 0 < B.n)
    {D D' J : Finset V} (hD' : D' ⊆ D) (hJ : J ∈ rt.components D')
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.restrictRset J (rt.assemble hU r1 r2 x g rdata).1.2 =
      rt.oldBlockAssembleJ B hn D J
        (fun b : {b : rt.BlockIndex D //
            rt.oldBlocksInComponentPred D J b} =>
          LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt) r1 r2 g rdata b.1) := by
  classical
  rw [rt.assemble_rootRecord_eq_fullBlock hU r1 r2 x g rdata]
  unfold oldBlockAssembleJ
  have h := rt.restrict_blockEquiv_symm_congr_component hD' hJ
    (z := LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt) r1 r2 g rdata)
    (z' := rt.extendBlockSet B hn D
      (rt.oldBlocksContainedIn D (rt.rootBlock J))
      (fun b : {b : rt.BlockIndex D //
          b ∈ rt.oldBlocksContainedIn D (rt.rootBlock J)} =>
        LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt) r1 r2 g rdata b.1))
    (by
      intro b
      unfold extendBlockSet
      rw [dif_pos (show b.1 ∈ rt.oldBlocksContainedIn D (rt.rootBlock J) from b.2)])
  simpa [oldBlockAssembleJ] using h

/-- The old block containing the old component `Uset` lies inside
`RootBlock (I \ D')`. -/
lemma oldBlockIdx_mem_oldBlocksContainedIn
    {D D' : Finset V} (hD' : D' ⊆ D)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) :
    (rt.oldBlockIdx hU r1 r2).1 ∈
      rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) := by
  classical
  change (Sum.inl ⟨Uset, hU⟩ : rt.BlockIndex D) ∈
    rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D'))
  rw [rt.mem_oldBlocksContainedIn]
  intro w hw
  rw [rt.mem_rootBlock]
  have hwRsetU : w.1 ∈ rt.Rset Uset :=
    (rt.mem_rootBlockIndex_inl D ⟨Uset, hU⟩ w).mp hw
  have hUsub : Uset ⊆ rt.I \ D := rt.component_subset_I_sdiff hU
  have hUsub' : Uset ⊆ rt.I \ D' := by
    intro v hv
    have hv' := hUsub hv
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hv').1,
        fun hvD' => (Finset.mem_sdiff.mp hv').2 (hD' hvD')⟩
  exact rt.Rset_mono hUsub' hwRsetU

/-- If two full old-block families agree on the union blocks, then the mapped
full-block kernel to `Rset(I \ D')` agrees. -/
lemma fullBlockKernel_map_congr_of_agree_on_union
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (x : ↥rt.I → U)
    (z1 z2 : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (hzz : ∀ b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')),
      z1 b = z2 b) :
    (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x z1).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.restrictRset (rt.I \ D') s.1.2)
      =
      (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x z2).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.restrictRset (rt.I \ D') s.1.2) := by
  classical
  let g1 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U := fun b => z1 b.1
  let g2 : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U := fun b => z2 b.1
  have hUunion : (rt.oldBlockIdx hU r1 r2).1 ∈
      rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')) :=
    rt.oldBlockIdx_mem_oldBlocksContainedIn hD' hU r1 r2
  have hf : rt.fOf hU r1 r2 g1 = rt.fOf hU r1 r2 g2 := by
    unfold fOf
    change (rt.rootBlockFunEquiv (U := U) Uset).symm
        (z1 (rt.oldBlockIdx hU r1 r2).1) =
      (rt.rootBlockFunEquiv (U := U) Uset).symm
        (z2 (rt.oldBlockIdx hU r1 r2).1)
    rw [hzz (rt.oldBlockIdx hU r1 r2).1 hUunion]
  have hkernel := rt.extendedKernel_eq_of_fOf_eq_of_bOf_eq
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
    (x1 := x) (x2 := x) (g1 := g1) (g2 := g2) hf rfl
  unfold fullBlockKernel
  simp_rw [FinProb.map_map]
  change (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g1).map
        (fun rdata => rt.restrictRset (rt.I \ D')
          (rt.assemble hU r1 r2 x g1 rdata).1.2)
      =
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x g2).map
        (fun rdata => rt.restrictRset (rt.I \ D')
          (rt.assemble hU r1 r2 x g2 rdata).1.2)
  rw [hkernel]
  congr 1
  funext rdata
  have hfam : ∀ b ∈ rt.oldBlocksContainedIn D (rt.rootBlock (rt.I \ D')),
      LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt)
          r1 r2 g1 rdata b =
        LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt)
          r1 r2 g2 rdata b := by
    intro b hb
    unfold LeafCondition.LeafRootedTree.assembleFullBlock
    by_cases h1 : b = Sum.inr r1
    · simp [h1]
    · by_cases h2 : b = Sum.inr r2
      · simp [h2]
      · simp only [h1, h2, dif_neg, if_false]
        change z1 b = z2 b
        exact hzz b hb
  rw [rt.assemble_restrictRset_union_eq_oldBlockAssemble B hn hD' hU r1 r2 x g1 rdata,
    rt.assemble_restrictRset_union_eq_oldBlockAssemble B hn hD' hU r1 r2 x g2 rdata]
  unfold oldBlockAssemble
  refine rt.restrict_blockEquiv_symm_congr_union hD' ?_
  intro b hb
  unfold extendBlockSet
  rw [dif_pos hb, dif_pos hb]
  exact hfam b hb

/-- The extended law, mapped to `Rset(I \ D')`, can be written as a bind over
the union old-block product. -/
lemma extendedKernelLaw_map_restrictRset_eq_union
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
      =
      (FinProb.pi (fun b : {b : rt.BlockIndex D //
          rt.oldBlocksInRootBlockPred D D' b} =>
          rt.blockDist B hpos D K x b.1)).bind
        (fun y => (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn x
          (fun b => if h : rt.oldBlocksInRootBlockPred D D' b then y ⟨b, h⟩
            else fun _ : ↥(rt.rootBlockIndex D b) => defaultU B hn)).map
          (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)) := by
  classical
  let P : rt.BlockIndex D → Prop := fun b => rt.oldBlocksInRootBlockPred D D' b
  let default : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U :=
    fun _ _ => defaultU B hn
  let Kmap : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) →
      FinProb (↥(rt.Rset (rt.I \ D')) → U) :=
    fun z => (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x z).map
      (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
  have hK : ∀ z1 z2,
      (∀ b, P b → z1 b = z2 b) → Kmap z1 = Kmap z2 := by
    intro z1 z2 hzz
    exact rt.fullBlockKernel_map_congr_of_agree_on_union B hpos hE D hDI
      K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn hD' x z1 z2
      (fun b hb => hzz b (show b ∈ rt.oldBlocksContainedIn D
        (rt.rootBlock (rt.I \ D')) from hb))
  have hfac := LeafCondition.pi_bind_of_depends_on_pred
    (p := fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)
    (P := P) (default := default) (K := Kmap) hK
  have hmap : (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
      = (FinProb.pi (fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)).bind
        Kmap := by
    rw [← rt.fullBlockLaw_bind_eq_extendedKernelLaw B hpos hE D hDI
      K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn x]
    rw [FinProb.map_bind]
  rw [hmap, hfac]

/-- The kernel on the union old-block product from the union representation. -/
noncomputable def unionBlockKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (D' : Finset V) (x : ↥rt.I → U) :
    (∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b},
      ↥(rt.rootBlockIndex D b.1) → U) →
    FinProb (↥(rt.Rset (rt.I \ D')) → U) :=
  fun z => (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn x
    (fun b => if h : rt.oldBlocksInRootBlockPred D D' b then z ⟨b, h⟩
      else fun _ : ↥(rt.rootBlockIndex D b) => defaultU B hn)).map
    (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)

/-- The kernel on the component-product representation: reindex the union blocks
by `oldBlockComponent`. -/
noncomputable def componentBlockKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (x : ↥rt.I → U) :
    (∀ J : ↥(rt.components D'),
      ∀ i : {i : {b : rt.BlockIndex D //
          rt.oldBlocksInRootBlockPred D D' b} //
          rt.oldBlockComponent hD' hDR i = J},
        ↥(rt.rootBlockIndex D i.1.1) → U) →
    FinProb (↥(rt.Rset (rt.I \ D')) → U) :=
  fun y => rt.unionBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn D' x
    ((LeafCondition.piPartitionEquiv
      (X := fun b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} =>
        ↥(rt.rootBlockIndex D b.1) → U)
      (fun b => rt.oldBlockComponent hD' hDR b)).symm y)

/-- The deterministic component kernel on a fiber of `oldBlockComponent`. -/
noncomputable def oldComponentKernel {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) (B : BipartiteHost U) (hn : 0 < B.n)
    (J : ↥(rt.components D')) :
    (∀ i : {i : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR i = J},
      ↥(rt.rootBlockIndex D i.1.1) → U) →
    FinProb (↥(rt.Rset J.1) → U) :=
  fun y => FinProb.pure (rt.oldBlockAssembleFiber hD' hDR B hn J y)

/-- Restrict a union old-block family to the fiber over a component. -/
noncomputable def restrictToFiber {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v) (J : ↥(rt.components D'))
    (z : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b},
      ↥(rt.rootBlockIndex D b.1) → U) :
    (∀ i : {i : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR i = J},
      ↥(rt.rootBlockIndex D i.1.1) → U) :=
  fun i => z i.1

/-- Replace the selected blocks in a fiber family by the resampled values. -/
noncomputable def modifyFiber {D D' : Finset V} (hD' : D' ⊆ D)
    (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D)) (rdata : rt.ResampleData U Uset yI)
    (J : ↥(rt.components D')) :
    (∀ i : {i : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR i = J},
      ↥(rt.rootBlockIndex D i.1.1) → U) →
    (∀ i : {i : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR i = J},
      ↥(rt.rootBlockIndex D i.1.1) → U) :=
  fun y i =>
    if h1 : i.1.1 = Sum.inr r1 then
      h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => rdata.2.1)
    else if h2 : i.1.1 = Sum.inr r2 then
      h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => rdata.2.2)
    else y i

lemma assembleFullBlock_restrictToFiber_eq_modifyFiber
    {D D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) (J : ↥(rt.components D'))
    (z : ∀ b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b},
      ↥(rt.rootBlockIndex D b.1) → U)
    (hg : ∀ (i : {i : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR i = J})
        (h1 : i.1.1 ≠ Sum.inr r1) (h2 : i.1.1 ≠ Sum.inr r2),
      g ⟨i.1.1, h1, h2⟩ = z i.1) :
    ∀ i : {i : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR i = J},
      LeafCondition.LeafRootedTree.assembleFullBlock (U := U) (rt := rt)
          r1 r2 g rdata i.1.1 =
        LeafCondition.LeafRootedTree.modifyFiber (rt := rt) hD' hDR r1 r2 rdata J
          (LeafCondition.LeafRootedTree.restrictToFiber (rt := rt) hD' hDR J z) i := by
  classical
  intro i
  unfold assembleFullBlock modifyFiber restrictToFiber
  by_cases h1 : i.1.1 = Sum.inr r1
  · simp [h1]
  · by_cases h2 : i.1.1 = Sum.inr r2
    · simp [h2]
    · simp [h1, h2, hg i h1 h2]

/-- Replace the two selected roots in a root record on `Rset J`. -/
noncomputable def modifyRsetJ {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D)) (J : Finset V)
    (rdata : rt.ResampleData U Uset yI) (w : ↥(rt.Rset J) → U) :
    (↥(rt.Rset J) → U) :=
  fun r =>
    if r.1 = r1.1 then rdata.2.1
    else if r.1 = r2.1 then rdata.2.2
    else w r

lemma modifyRsetJ_eq_self_of_not_mem
    {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (r1 r2 : ↥(rt.Rset D)) (J : Finset V)
    (rdata : rt.ResampleData U Uset yI) (w : ↥(rt.Rset J) → U)
    (h1 : r1.1 ∉ rt.Rset J) (h2 : r2.1 ∉ rt.Rset J) :
    rt.modifyRsetJ r1 r2 J rdata w = w := by
  funext r
  unfold modifyRsetJ
  have hr1 : r.1 ≠ r1.1 := by
    intro h
    exact h1 (h ▸ r.2)
  have hr2 : r.1 ≠ r2.1 := by
    intro h
    exact h2 (h ▸ r.2)
  simp [hr1, hr2]

lemma selectedRoot_not_mem_Rset_of_ne
    {D D' : Finset V} {yI : ↥rt.I} {J J0 : ↥(rt.components D')}
    (hne : J ≠ J0) (hyJ0 : yI.1 ∈ J0.1)
    (r : ↥(rt.Rset D))
    (hr : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ = yI) :
    r.1 ∉ rt.Rset J.1 := by
  classical
  intro hrJ
  have hparent : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ J.1 :=
    rt.rootParent_mem_of_mem_Rset (D := J.1) hrJ
  rw [hr] at hparent
  have hJeq : J.1 = J0.1 :=
    rt.component_eq_of_mem_inter J.2 J0.2 hparent hyJ0
  exact hne (Subtype.ext hJeq)

/-- Restricting the assembled root record of a full block family to `Rset J`
equals replacing the selected roots in the old restriction to `Rset J`. -/
lemma restrictRset_assemble_eq_modifyRsetJ
    {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (x : ↥rt.I → U)
    (z : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (rdata : rt.ResampleData U Uset yI) (J : Finset V) :
    rt.restrictRset J (rt.assemble hU r1 r2 x
        (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata).1.2 =
      rt.modifyRsetJ r1 r2 J rdata
        (rt.restrictRset J ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z)) := by
  classical
  funext r
  let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R J r.2⟩
  change (rt.assemble hU r1 r2 x
      (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata).1.2 rRoot =
    (if r.1 = r1.1 then rdata.2.1 else if r.1 = r2.1 then rdata.2.2 else
      rt.restrictRset J ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z) r)
  by_cases h1 : r.1 = r1.1
  · rw [if_pos h1]
    have heq : rRoot = (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) :=
      Subtype.ext h1
    rw [heq]
    exact rt.assemble_selected_value_left hU r1 r2 x
      (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata
  · rw [if_neg h1]
    by_cases h2 : r.1 = r2.1
    · rw [if_pos h2]
      have heq : rRoot = (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) :=
        Subtype.ext h2
      rw [heq]
      exact rt.assemble_selected_value_right hU r1 r2 h12 x
        (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata
    · rw [if_neg h2]
      have hb1 : LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot ≠ Sum.inr r1 := by
        intro hb
        have hmem : rRoot ∈ rt.rootBlockIndex D (Sum.inr r1) := by
          rw [← hb]
          exact LeafCondition.mem_blockOf (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) rRoot
        have heq : rRoot = (⟨r1.1, rt.Rset_subset_R D r1.2⟩ : ↥rt.R) :=
          (rt.mem_rootBlockIndex_inr D r1 rRoot).mp hmem
        exact h1 (congrArg Subtype.val heq)
      have hb2 : LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot ≠ Sum.inr r2 := by
        intro hb
        have hmem : rRoot ∈ rt.rootBlockIndex D (Sum.inr r2) := by
          rw [← hb]
          exact LeafCondition.mem_blockOf (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) rRoot
        have heq : rRoot = (⟨r2.1, rt.Rset_subset_R D r2.2⟩ : ↥rt.R) :=
          (rt.mem_rootBlockIndex_inr D r2 rRoot).mp hmem
        exact h2 (congrArg Subtype.val heq)
      let b := LeafCondition.blockOf (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) rRoot
      have hmem : rRoot ∈ rt.rootBlockIndex D b :=
        LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) rRoot
      rw [rt.assemble_root_apply hU r1 r2 x
        (fun b : rt.OtherBlockIndex D r1 r2 => z b.1) rdata rRoot hb1 hb2]
      change z b ⟨rRoot, hmem⟩ =
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm z) rRoot
      rw [LeafCondition.blockEquiv_symm_apply]

lemma componentRsetEquivRset_assemble_eq_update
    {D D' : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (x : ↥rt.I → U) (w : ↥rt.R → U) (rdata : rt.ResampleData U Uset yI)
    {J0 : ↥(rt.components D')} (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI) :
    rt.componentRsetEquivRset D'
      (rt.restrictRset (rt.I \ D')
        (rt.assemble hU r1 r2 x
          (fun b : rt.OtherBlockIndex D r1 r2 =>
            (LeafCondition.blockEquiv (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D) w) b.1) rdata).1.2)
      =
      Function.update
        (rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') w))
        J0
        (rt.modifyRsetJ r1 r2 J0.1 rdata (rt.restrictRset J0.1 w)) := by
  classical
  have hw : (LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm
      (LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) = w := by
    simp
  funext J
  funext r
  by_cases hJ : J = J0
  · subst hJ
    rw [rt.componentRsetEquivRset_apply]
    rw [rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2)]
    rw [rt.restrictRset_assemble_eq_modifyRsetJ hU r1 r2 h12 x
      (LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) rdata J.1]
    rw [Function.update_self]
    rw [hw]
  · rw [rt.componentRsetEquivRset_apply]
    rw [rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2)]
    rw [rt.restrictRset_assemble_eq_modifyRsetJ hU r1 r2 h12 x
      (LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) rdata J.1]
    rw [Function.update_of_ne hJ]
    rw [rt.componentRsetEquivRset_apply]
    rw [rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2)]
    rw [hw]
    have hnr1 : r1.1 ∉ rt.Rset J.1 :=
      rt.selectedRoot_not_mem_Rset_of_ne hJ hyJ0 r1 hr1
    have hnr2 : r2.1 ∉ rt.Rset J.1 :=
      rt.selectedRoot_not_mem_Rset_of_ne hJ hyJ0 r2 hr2
    rw [rt.modifyRsetJ_eq_self_of_not_mem r1 r2 J.1 rdata
      (rt.restrictRset J.1 w) hnr1 hnr2]

/-- Extract the U-block root function from a root record on `Rset J`. -/
noncomputable def uBlockFun {J : Finset V} {Uset : Finset V}
    (hUsubJ : Uset ⊆ J) (w : ↥(rt.Rset J) → U) :
    ↥(rt.Rset Uset) → U :=
  fun r => w ⟨r.1, rt.Rset_mono hUsubJ r.2⟩

lemma fOf_eq_uBlockFun_restrictRset
    {D : Finset V} {Uset : Finset V}
    (hU : Uset ∈ rt.components D) {J : Finset V} (hUsubJ : Uset ⊆ J)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) (w : ↥rt.R → U) :
    rt.fOf hU r1 r2
        (fun b : rt.OtherBlockIndex D r1 r2 =>
          (LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w) b.1) =
      rt.uBlockFun hUsubJ (rt.restrictRset J w) := by
  classical
  let z := LeafCondition.blockEquiv (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) w
  let ω : rt.Sample U := (x, w)
  unfold fOf uBlockFun
  change (rt.rootBlockFunEquiv (U := U) Uset).symm (z (Sum.inl ⟨Uset, hU⟩)) =
    fun r : ↥(rt.Rset Uset) =>
      rt.restrictRset J w ⟨r.1, rt.Rset_mono hUsubJ r.2⟩
  have hz : z (Sum.inl ⟨Uset, hU⟩) =
      rt.rootBlockFunEquiv (U := U) Uset (rt.localW Uset ω) := by
    simpa [z, ω] using
      rt.blockEquiv_inl_eq_rootBlockFunEquiv_localW D hU ω
  rw [hz, Equiv.symm_apply_apply]
  funext r
  change w ⟨r.1, rt.Rset_subset_R Uset r.2⟩ =
    w ⟨r.1, rt.Rset_subset_R J (rt.Rset_mono hUsubJ r.2)⟩
  congr 1

/-- Extend the U-block root function to an `OtherBlockIndex` family by putting
default functions on all other blocks. -/
noncomputable def uBlockFamily (B : BipartiteHost U) (hn : 0 < B.n)
    {D : Finset V} {Uset : Finset V}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    {J : Finset V} (hUsubJ : Uset ⊆ J) (w : ↥(rt.Rset J) → U) :
    ∀ b : rt.OtherBlockIndex D r1 r2, ↥(rt.rootBlockIndex D b.1) → U :=
  fun b =>
    if h : b = rt.oldBlockIdx hU r1 r2 then
      h.symm ▸ (rt.rootBlockFunEquiv (U := U) Uset) (rt.uBlockFun hUsubJ w)
    else
      fun _ => defaultU B hn

lemma fOf_uBlockFamily (B : BipartiteHost U) (hn : 0 < B.n)
    {D : Finset V} {Uset : Finset V}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    {J : Finset V} (hUsubJ : Uset ⊆ J)
    (w : ↥(rt.Rset J) → U) :
    rt.fOf hU r1 r2 (rt.uBlockFamily B hn hU r1 r2 hUsubJ w) =
      rt.uBlockFun hUsubJ w := by
  classical
  unfold fOf uBlockFamily
  simp [Equiv.symm_apply_apply]

/-- The stochastic resampling kernel on the component root record containing the
selected pair. -/
noncomputable def resampleComponentKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {J : Finset V} (hUsubJ : Uset ⊆ J) (x : ↥rt.I → U) :
    (↥(rt.Rset J) → U) → FinProb (↥(rt.Rset J) → U) :=
  fun w =>
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
        (rt.uBlockFamily B hn hU r1 r2 hUsubJ w)).map
      (fun rdata => rt.modifyRsetJ r1 r2 J rdata w)

lemma fullBlockKernel_map_componentRset_eq_pi_update
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} {J0 : ↥(rt.components D')}
    (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
        (LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w)).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2))
      =
      FinProb.pi (fun J : ↥(rt.components D') =>
        if hJJ : J = J0 then
          hJJ.symm ▸ (rt.resampleComponentKernel B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn hUsubJ0 x (rt.restrictRset J0.1 w))
        else
          FinProb.pure (rt.restrictRset J.1 w)) := by
  classical
  let z := LeafCondition.blockEquiv (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) w
  let g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U := fun b => z b.1
  let oldFam : (J : ↥(rt.components D')) → (↥(rt.Rset J.1) → U) :=
    fun J => rt.restrictRset J.1 w
  let p := rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn x
    (rt.uBlockFamily B hn hU r1 r2 hUsubJ0 (rt.restrictRset J0.1 w))
  let f : rt.ResampleData U Uset yI → (↥(rt.Rset J0.1) → U) :=
    fun rdata => rt.modifyRsetJ r1 r2 J0.1 rdata (rt.restrictRset J0.1 w)
  have hf : rt.fOf hU r1 r2 g =
      rt.fOf hU r1 r2 (rt.uBlockFamily B hn hU r1 r2 hUsubJ0
        (rt.restrictRset J0.1 w)) := by
    rw [rt.fOf_eq_uBlockFun_restrictRset hU hUsubJ0 r1 r2 x w,
      rt.fOf_uBlockFamily B hn hU r1 r2 hUsubJ0 (rt.restrictRset J0.1 w)]
  have hker : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn x g = p :=
    rt.extendedKernel_eq_of_fOf_eq_of_bOf_eq B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn
      (x1 := x) (x2 := x) (g1 := g)
      (g2 := rt.uBlockFamily B hn hU r1 r2 hUsubJ0 (rt.restrictRset J0.1 w))
      hf rfl
  have hmap : ∀ rdata : rt.ResampleData U Uset yI,
      rt.componentRsetEquivRset D'
        (rt.restrictRset (rt.I \ D') (rt.assemble hU r1 r2 x g rdata).1.2) =
      Function.update oldFam J0 (f rdata) := by
    intro rdata
    have h := rt.componentRsetEquivRset_assemble_eq_update hU r1 r2 h12 x w rdata
      hyJ0 hr1 hr2
    have hold : rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') w) =
        oldFam := by
      funext J
      funext r
      rw [rt.componentRsetEquivRset_apply,
        rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2)]
    rw [hold] at h
    simpa [g, oldFam, f, z] using h
  change ((rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).map
      (fun rdata => rt.assemble hU r1 r2 x g rdata)).map
      (fun s : rt.ExtSample U Uset yI =>
        rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2)) = _
  rw [FinProb.map_map]
  change (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).map
      (fun rdata => rt.componentRsetEquivRset D'
        (rt.restrictRset (rt.I \ D') (rt.assemble hU r1 r2 x g rdata).1.2)) = _
  rw [hker]
  have hmap' : (fun rdata : rt.ResampleData U Uset yI =>
      rt.componentRsetEquivRset D'
        (rt.restrictRset (rt.I \ D') (rt.assemble hU r1 r2 x g rdata).1.2)) =
      (fun rdata => Function.update oldFam J0 (f rdata)) := by
    funext rdata
    exact hmap rdata
  rw [hmap']
  rw [FinProb.map_update_pi p J0 f oldFam]
  congr 1

lemma fullBlockKernel_map_restrictRset_eq_resampleComponentKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (h12 : r1 ≠ r2)
    {J : Finset V} (hUsubJ : Uset ⊆ J) (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
        (LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w)).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)
      =
      rt.resampleComponentKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn hUsubJ x (rt.restrictRset J w) := by
  classical
  let z := LeafCondition.blockEquiv (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D) w
  let g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U := fun b => z b.1
  have hf : rt.fOf hU r1 r2 g =
      rt.fOf hU r1 r2
        (rt.uBlockFamily B hn hU r1 r2 hUsubJ (rt.restrictRset J w)) := by
    rw [rt.fOf_eq_uBlockFun_restrictRset hU hUsubJ r1 r2 x w,
      rt.fOf_uBlockFamily B hn hU r1 r2 hUsubJ (rt.restrictRset J w)]
  have hker : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn x g =
      rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn x
        (rt.uBlockFamily B hn hU r1 r2 hUsubJ (rt.restrictRset J w)) :=
    rt.extendedKernel_eq_of_fOf_eq_of_bOf_eq B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn
      (x1 := x) (x2 := x) (g1 := g)
      (g2 := rt.uBlockFamily B hn hU r1 r2 hUsubJ (rt.restrictRset J w))
      hf rfl
  have hmap : ∀ rdata : rt.ResampleData U Uset yI,
      rt.restrictRset J (rt.assemble hU r1 r2 x g rdata).1.2 =
        rt.modifyRsetJ r1 r2 J rdata (rt.restrictRset J w) := by
    intro rdata
    have h := rt.restrictRset_assemble_eq_modifyRsetJ hU r1 r2 h12 x z rdata J
    have hw : (LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z = w := by
      simp [z]
    simpa [g, hw] using h
  change ((rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x g).map
      (fun rdata => rt.assemble hU r1 r2 x g rdata)).map
      (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) = _
  rw [FinProb.map_map]
  rw [hker]
  unfold resampleComponentKernel
  congr 1
  funext rdata
  exact hmap rdata

lemma newRootKernelMarginal_bind_resampleComponentKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J : Finset V} (hJ : J ∈ rt.components D')
    (hyJ : yI.1 ∈ J) (hUsubJ : Uset ⊆ J) (x : ↥rt.I → U) :
    (rt.newRootKernelMarginal B hpos hn D J K
        (rt.restrictX x J (rt.component_subset_I hJ))).bind
        (rt.resampleComponentKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn hUsubJ x)
      =
      rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn J
        (rt.restrictX x J (rt.component_subset_I hJ)) := by
  classical
  let xJ := rt.restrictX x J (rt.component_subset_I hJ)
  let T := rt.resampleComponentKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn hUsubJ x
  let p := FinProb.pi (fun b : rt.BlockIndex D => rt.blockDist B hpos D K x b)
  let wOf : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) →
      (↥(rt.Rset J) → U) :=
    fun z => rt.restrictRset J
      ((LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm z)
  let oldMarg := rt.newRootKernelMarginal B hpos hn D J K xJ
  let newMarg := rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn J xJ
  change oldMarg.bind T = newMarg
  have hnew : newMarg =
      (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) := by
    exact (rt.extendedKernelLaw_map_restrictRset_eq_newRootKernelMarginalSelected
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
      hD' hJ hyJ hUsubJ hDR x).symm
  have hnew2 : newMarg = p.bind (fun z =>
      (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x z).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2)) := by
    rw [hnew]
    rw [← rt.fullBlockLaw_bind_eq_extendedKernelLaw B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn x]
    rw [FinProb.map_bind]
  have hperz : ∀ z, (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn x z).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset J s.1.2) =
      T (wOf z) := by
    intro z
    let w := (LeafCondition.blockEquiv (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm z
    have hz : LeafCondition.blockEquiv (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w = z := by
      simp [w]
    rw [← hz]
    have h := rt.fullBlockKernel_map_restrictRset_eq_resampleComponentKernel
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn h12
      hUsubJ x w
    simpa [T, wOf, w] using h
  have hnew3 : newMarg = p.bind (fun z => T (wOf z)) := by
    rw [hnew2]
    exact FinProb.bind_congr p _ _ hperz
  have hmap_w : p.map wOf =
      (rt.rootLaw B hpos D K x).map (rt.restrictRset J) := by
    rw [← rt.rootLaw_map_restrictRset_eq B hpos K x]
  have hx : ∀ v : ↥rt.I, ∀ hv : v.1 ∈ J, x v = xJ ⟨v.1, hv⟩ := by
    intro v hv
    dsimp only [xJ]
    change x v = x ⟨v.1, rt.component_subset_I hJ hv⟩
    congr 1
  have hold : (rt.rootLaw B hpos D K x).map (rt.restrictRset J) = oldMarg := by
    exact rt.rootLaw_map_restrict_eq_of_agree B hpos hn hD' hJ hDR K xJ x hx
  have hmap_w_old : p.map wOf = oldMarg := by
    rw [hmap_w, hold]
  have hbind : p.bind (fun z => T (wOf z)) = oldMarg.bind T := by
    rw [← FinProb.bind_map_left (p := p) (f := wOf) (K := T)]
    rw [hmap_w_old]
  exact hbind.symm.trans hnew3.symm

/-- The extended law at a fixed interior assignment is the old root law bound
with the resampling kernel transported to the old root record. -/
lemma extendedKernelLaw_eq_rootLaw_bind_fullBlockKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (x : ↥rt.I → U) :
    rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
      =
      (rt.rootLaw B hpos D K x).bind
        (fun w : ↥rt.R → U =>
          rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn x
            (LeafCondition.blockEquiv (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D) w)) := by
  classical
  rw [← rt.fullBlockLaw_bind_eq_extendedKernelLaw B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn x]
  unfold rootLaw
  rw [FinProb.bind_map_left]
  congr 1
  funext z
  rw [Equiv.apply_symm_apply]

lemma extendedKernelLaw_map_eq_bind {β : Type*} [Fintype β] [DecidableEq β]
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U) (f : rt.ExtSample U Uset yI → β) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map f =
      (rt.otherBlockLaw B hpos D K x r1 r2).bind
        (fun g => (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).map
          (fun rdata => f (rt.assemble hU r1 r2 x g rdata))) := by
  classical
  unfold extendedKernelLaw
  rw [FinProb.map_bind]
  refine FinProb.bind_congr _ _ _ fun g => ?_
  rw [FinProb.map_map]
  rfl

lemma rootLaw_newRootKernelSelected_map_restrictRset
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) (D' : Finset V) (x : ↥rt.I → U) :
    ((rt.rootLaw B hpos D'
        (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' J) x).map
        (rt.restrictRset (rt.I \ D'))).map (rt.componentRsetEquivRset D')
      =
      FinProb.pi (fun J : ↥(rt.components D') =>
        rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
          hU uI yI huU hyB r1 r2 hn D' J.1
          (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)) := by
  classical
  rw [rt.rootLaw_map_restrictRset_components B hpos D'
    (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J) x]
  exact LeafCondition.map_equiv_symm_map_equiv (rt.componentRsetEquivRset D')
    (FinProb.pi (fun J : ↥(rt.components D') =>
      rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J.1
        (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩)))

set_option maxHeartbeats 4000000 in
lemma extendedKernelLaw_componentFamily_eq_newRootKernelSelected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) :
    ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)).map
        (rt.componentRsetEquivRset D')
      =
      ((rt.rootLaw B hpos D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J) x).map
          (rt.restrictRset (rt.I \ D'))).map
        (rt.componentRsetEquivRset D') := by
  classical
  let κ := ↥(rt.components D')
  let e := rt.componentRsetEquivRset (U := U) D'
  let xJ : (J : κ) → (↥J.1 → U) :=
    fun J => rt.restrictX x J.1 (rt.component_subset_I J.2)
  let oldMarg : (J : κ) → FinProb (↥(rt.Rset J.1) → U) :=
    fun J => rt.newRootKernelMarginal B hpos hn D J.1 K (xJ J)
  let T := rt.resampleComponentKernel B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB r1 r2 hn hUsubJ0 x
  let KJ : (J : κ) → (↥(rt.Rset J.1) → U) → FinProb (↥(rt.Rset J.1) → U) :=
    fun J =>
      if hJ : J = J0 then
        hJ.symm ▸ (fun y0 : (↥(rt.Rset J0.1) → U) => T y0)
      else
        fun yj => FinProb.pure yj
  let localK : ((J : κ) → (↥(rt.Rset J.1) → U)) →
      FinProb ((J : κ) → (↥(rt.Rset J.1) → U)) :=
    fun y => FinProb.pi (fun J : κ => KJ J (y J))
  let F : (↥rt.R → U) → ((J : κ) → (↥(rt.Rset J.1) → U)) :=
    fun w => e (rt.restrictRset (rt.I \ D') w)
  have hF : ∀ (w : ↥rt.R → U) (J : κ),
      (F w) J = rt.restrictRset J.1 w := by
    intro w J
    funext r
    change (rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') w)) J r =
      rt.restrictRset J.1 w r
    rw [rt.componentRsetEquivRset_apply,
      rt.restrictRset_apply_of_subset (rt.component_subset_I_sdiff J.2)]
  have hlocal : ∀ w : ↥rt.R → U,
      (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
        (LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w)).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2))
      = localK (F w) := by
    intro w
    rw [rt.fullBlockKernel_map_componentRset_eq_pi_update B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 h12 hn hUsubJ0 hyJ0 hr1 hr2 x w]
    dsimp only [localK]
    congr 1
    funext J
    by_cases hJ : J = J0
    · cases hJ
      simp [KJ, hF w J0]
      rfl
    · simp only [KJ, dif_neg hJ, hF w J]
  have hext : ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)).map e
      = (FinProb.pi oldMarg).bind localK := by
    rw [FinProb.map_map]
    rw [rt.extendedKernelLaw_eq_rootLaw_bind_fullBlockKernel B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 hn x]
    rw [FinProb.map_bind]
    have hcongr : ∀ w : ↥rt.R → U,
        (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x
          (LeafCondition.blockEquiv (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w)).map
          (e ∘ (fun s : rt.ExtSample U Uset yI =>
            rt.restrictRset (rt.I \ D') s.1.2)) = localK (F w) := by
      intro w
      change (rt.fullBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x
        (LeafCondition.blockEquiv (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w)).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.componentRsetEquivRset D' (rt.restrictRset (rt.I \ D') s.1.2))
        = localK (F w)
      exact hlocal w
    rw [FinProb.bind_congr (p := rt.rootLaw B hpos D K x) _ _ hcongr]
    rw [← FinProb.bind_map_left (p := rt.rootLaw B hpos D K x) (f := F) (K := localK)]
    have holdF : (rt.rootLaw B hpos D K x).map F = FinProb.pi oldMarg := by
      change (rt.rootLaw B hpos D K x).map (e ∘ rt.restrictRset (rt.I \ D')) = _
      rw [← FinProb.map_map]
      rw [rt.rootLaw_map_restrictRset_old_components B hpos hn hD' hDR K x]
      exact LeafCondition.map_equiv_symm_map_equiv e (FinProb.pi oldMarg)
    rw [holdF]
  have hpi : (FinProb.pi oldMarg).bind localK
      = FinProb.pi (fun J : κ => (oldMarg J).bind (KJ J)) := by
    change (FinProb.pi oldMarg).bind
      (fun y => FinProb.pi (fun J : κ => KJ J (y J))) = _
    exact FinProb.pi_bind_pi oldMarg KJ
  have hfactor : (fun J : κ => (oldMarg J).bind (KJ J)) =
      (fun J : κ =>
        if hJ : J = J0 then
          hJ.symm ▸ (rt.newRootKernelMarginalSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn J0.1 (xJ J0))
        else
          oldMarg J) := by
    funext J
    by_cases hJ : J = J0
    · cases hJ
      simp only [KJ]
      exact rt.newRootKernelMarginal_bind_resampleComponentKernel
        B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
        hD' hDR J0.2 hyJ0 hUsubJ0 x
    · simp only [KJ, dif_neg hJ]
      exact FinProb.bind_pure_id (oldMarg J)
  have hfamilies : (fun J : κ => (oldMarg J).bind (KJ J)) =
      (fun J : κ =>
        rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn D' J.1 (xJ J)) := by
    rw [hfactor]
    funext J
    by_cases hJ : J = J0
    · cases hJ
      rw [rt.newRootKernelSelected_eq_of_mem B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J0.1 hyJ0]
      simp
    · have hyJnot : yI.1 ∉ J.1 := by
        intro hyJ
        have hJeq : J.1 = J0.1 :=
          rt.component_eq_of_mem_inter J.2 J0.2 hyJ hyJ0
        exact hJ (Subtype.ext hJeq)
      rw [rt.newRootKernelSelected_eq_of_not_mem B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J.1 hyJnot]
      simp [hJ]
      rfl
  have hnew := rt.rootLaw_newRootKernelSelected_map_restrictRset
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn D' x
  calc
    ((rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)).map e
        = (FinProb.pi oldMarg).bind localK := hext
    _ = FinProb.pi (fun J : κ => (oldMarg J).bind (KJ J)) := hpi
    _ = FinProb.pi (fun J : κ =>
          rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn D' J.1 (xJ J)) := by rw [hfamilies]
    _ = ((rt.rootLaw B hpos D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J) x).map
          (rt.restrictRset (rt.I \ D'))).map
        (rt.componentRsetEquivRset D') := by
        rw [hnew]
        rfl

lemma extendedKernelLaw_map_restrictRset_eq_newRootKernelSelected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
      =
      (rt.rootLaw B hpos D'
          (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn D' J) x).map
        (rt.restrictRset (rt.I \ D')) := by
  let A := (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x).map
    (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
  let B' := (rt.rootLaw B hpos D'
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J) x).map
    (rt.restrictRset (rt.I \ D'))
  change A = B'
  have h := rt.extendedKernelLaw_componentFamily_eq_newRootKernelSelected
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
    hD' hDR hUsubJ0 hyJ0 hr1 hr2 x
  have h' := congrArg
    (fun p : FinProb ((J : ↥(rt.components D')) → (↥(rt.Rset J.1) → U)) =>
      p.map (rt.componentRsetEquivRset D').symm) h
  rw [LeafCondition.map_equiv_map_equiv_symm (rt.componentRsetEquivRset D') A] at h'
  rw [LeafCondition.map_equiv_map_equiv_symm (rt.componentRsetEquivRset D') B'] at h'
  exact h'

lemma oldComponentKernel_marginal
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hn : 0 < B.n)
    {D D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (J : ↥(rt.components D')) :
    (FinProb.pi (fun b : {b : {b : rt.BlockIndex D //
        rt.oldBlocksInRootBlockPred D D' b} //
        rt.oldBlockComponent hD' hDR b = J} =>
        rt.blockDist B hpos D K x b.1.1)).bind
        (rt.oldComponentKernel hD' hDR B hn J)
      = rt.newRootKernelMarginal B hpos hn D J.1 K
          (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩) := by
  classical
  unfold oldComponentKernel
  rw [FinProb.bind_pure]
  exact rt.oldBlockAssembleFiber_eq_marginal B hpos hn hD' hDR K x J

lemma extendedKernelLaw_map_restrictRset_eq_component_product
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (x : ↥rt.I → U) :
    (rt.extendedKernelLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn x).map
        (fun s : rt.ExtSample U Uset yI => rt.restrictRset (rt.I \ D') s.1.2)
      =
      (FinProb.pi (fun J : ↥(rt.components D') =>
        FinProb.pi (fun i : {i : {b : rt.BlockIndex D //
            rt.oldBlocksInRootBlockPred D D' b} //
            rt.oldBlockComponent hD' hDR i = J} =>
          rt.blockDist B hpos D K x i.1.1))).bind
        (rt.componentBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn hD' hDR x) := by
  classical
  rw [rt.extendedKernelLaw_map_restrictRset_eq_union B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 hn hD' x]
  change (FinProb.pi (fun b : {b : rt.BlockIndex D //
      rt.oldBlocksInRootBlockPred D D' b} =>
      rt.blockDist B hpos D K x b.1)).bind
      (rt.unionBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' x)
    = _
  rw [LeafCondition.pi_bind_partition
    (p := fun b : {b : rt.BlockIndex D // rt.oldBlocksInRootBlockPred D D' b} =>
      rt.blockDist B hpos D K x b.1)
    (f := fun b => rt.oldBlockComponent hD' hDR b)
    (K := rt.unionBlockKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn D' x)]
  rfl

end LeafRootedTree

end LeafCondition
