import LeafCondition.PhaseResampling
import LeafCondition.PhaseFactorization
import LeafCondition.PhaseMarginalLoss
import LeafCondition.PiMarginalComplement
import Mathlib

/-!
# Acceptance events for the extended one-edge law

This file defines the comparison event, the full acceptance event and the
accepted mass for the one-edge resampling law.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace FinProb

variable {α β : Type*} [Fintype α] [Fintype β]

lemma bind_acceptedSum (p : FinProb α) (K : α → FinProb β)
    (g : β → ℝ) (S : Finset β) :
    (∑ b ∈ S, (p.bind K).mass b * g b) =
      ∑ a, p.mass a * ∑ b ∈ S, (K a).mass b * g b := by
  classical
  simp_rw [FinProb.bind_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ b ∈ S, (p.mass a * (K a).mass b) * g b)
        = ∑ b ∈ S, p.mass a * ((K a).mass b * g b) := by
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = p.mass a * (∑ b ∈ S, (K a).mass b * g b) := by
          rw [Finset.mul_sum]

lemma map_acceptedSum [DecidableEq β] (L : FinProb α) (f : α → β)
    (g : β → ℝ) (S : Finset β) :
    (∑ b ∈ S, (L.map f).mass b * g b) =
      ∑ a, L.mass a * (if f a ∈ S then g (f a) else 0) := by
  classical
  simp_rw [FinProb.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a ∈ S
  · rw [Finset.sum_eq_single (f a)]
    · simp [h]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      simp
    · intro hnot
      exact absurd h hnot
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro b hb
      have hne : f a ≠ b := by
        intro hb'
        exact h (hb' ▸ hb)
      simp [hne]

end FinProb

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def comparisonEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (ε : ℝ) : Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s =>
    let x : ↥rt.I → U := s.1.1
    let f : ↥(rt.Rset Uset) → U := rt.localW Uset s.1
    let b : U := x ⟨yI.1, rt.Bset_subset_I Uset hyB⟩
    let z : ↥(rt.Bset Uset \ {yI.1}) → U := rt.zOnB Uset yI.1 x
    match s.2 with
    | none => False
    | some z' =>
        rt.theta B hpos hE D K hU yI f z b ≤
          rt.theta B hpos hE D K hU yI f z' b ∧
        ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f b)

noncomputable def acceptanceEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s =>
    s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ ∧
    rt.IsGlobalEmbedding B s.1 ∧
    s ∈ rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε)

noncomputable def nonEmbeddingEvent (B : BipartiteHost U)
    (Uset : Finset V) (yI : ↥rt.I) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s => ¬ rt.IsGlobalEmbedding B s.1)

noncomputable def embeddingEvent (B : BipartiteHost U)
    (Uset : Finset V) (yI : ↥rt.I) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s => rt.IsGlobalEmbedding B s.1)

lemma mem_acceptanceEvent {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    {s : rt.ExtSample U Uset yI} :
    s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ↔
      s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ ∧
      rt.IsGlobalEmbedding B s.1 ∧
      s ∈ rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε := by
  simp [acceptanceEvent]

lemma mem_nonEmbeddingEvent {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) {s : rt.ExtSample U Uset yI} :
    s ∈ rt.nonEmbeddingEvent B Uset yI ↔ ¬ rt.IsGlobalEmbedding B s.1 := by
  simp [nonEmbeddingEvent]

lemma mem_embeddingEvent {Uset : Finset V} {yI : ↥rt.I}
    (B : BipartiteHost U) {s : rt.ExtSample U Uset yI} :
    s ∈ rt.embeddingEvent B Uset yI ↔ rt.IsGlobalEmbedding B s.1 := by
  simp [embeddingEvent]

lemma nonEmbeddingEvent_eq_sdiff (B : BipartiteHost U)
    (Uset : Finset V) (yI : ↥rt.I) :
    rt.nonEmbeddingEvent B Uset yI =
      Finset.univ \ rt.embeddingEvent B Uset yI := by
  ext s
  rw [rt.mem_nonEmbeddingEvent, Finset.mem_sdiff, rt.mem_embeddingEvent]
  simp

noncomputable def extendedAcceptedMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S : Finset (rt.ExtSample U Uset yI)) : ℝ :=
  ∑ s ∈ S,
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn).mass s *
      rt.acceptanceProduct B hpos D hDI K h l s.1

lemma mem_comparisonEvent_iff
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (ε : ℝ) (s : rt.ExtSample U Uset yI) :
    s ∈ rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ↔
      (let x : ↥rt.I → U := s.1.1
       let f : ↥(rt.Rset Uset) → U := rt.localW Uset s.1
       let b : U := x ⟨yI.1, rt.Bset_subset_I Uset hyB⟩
       let z : ↥(rt.Bset Uset \ {yI.1}) → U := rt.zOnB Uset yI.1 x
       match s.2 with
       | none => False
       | some z' =>
           rt.theta B hpos hE D K hU yI f z b ≤
             rt.theta B hpos hE D K hU yI f z' b ∧
           ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f b) := by
  change s ∈ Finset.univ.filter (fun s =>
      let x : ↥rt.I → U := s.1.1
      let f : ↥(rt.Rset Uset) → U := rt.localW Uset s.1
      let b : U := x ⟨yI.1, rt.Bset_subset_I Uset hyB⟩
      let z : ↥(rt.Bset Uset \ {yI.1}) → U := rt.zOnB Uset yI.1 x
      match s.2 with
      | none => False
      | some z' =>
          rt.theta B hpos hE D K hU yI f z b ≤
            rt.theta B hpos hE D K hU yI f z' b ∧
          ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f b) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_resampleComparisonEvent_iff
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (p : rt.ResampleData U Uset yI) :
    p ∈ rt.resampleComparisonEvent B hpos hE D K hU yI f b z ↔
      (match p.1 with
       | none => False
       | some z' =>
           rt.theta B hpos hE D K hU yI f z b ≤
             rt.theta B hpos hE D K hU yI f z' b) := by
  change p ∈ Finset.univ.filter (fun p =>
      match p.1 with
      | none => False
      | some z' =>
          rt.theta B hpos hE D K hU yI f z b ≤
            rt.theta B hpos hE D K hU yI f z' b) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma blockOf_rootBlockIndex_not_inr {D : Finset V} (w : ↥rt.R)
    (hID : w.1 ∈ rt.Rset (rt.I \ D)) (r : ↥(rt.Rset D)) :
    LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w ≠
      Sum.inr r := by
  classical
  intro hb
  have hmem : w ∈ rt.rootBlockIndex D (Sum.inr r) := by
    rw [← hb]
    exact LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w
  have hw : w = ⟨r.1, rt.Rset_subset_R D r.2⟩ :=
    (rt.mem_rootBlockIndex_inr D r w).mp hmem
  have hD : w.1 ∈ rt.Rset D := by
    rw [congrArg Subtype.val hw]
    exact r.2
  exact False.elim (Finset.disjoint_left.mp (rt.Rset_disjoint_sdiff D) hD hID)

lemma blockOf_rootBlockIndex_eq_inl {D : Finset V} (w : ↥rt.R)
    (hID : w.1 ∈ rt.Rset (rt.I \ D)) :
    ∃ J : ↥(rt.components D),
      LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w =
        Sum.inl J := by
  classical
  have hmem :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w
  cases hb : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w with
  | inl J => exact ⟨J, rfl⟩
  | inr r =>
      have hmem' : w ∈ rt.rootBlockIndex D (Sum.inr r) := by
        rwa [hb] at hmem
      have hw := (rt.mem_rootBlockIndex_inr D r w).mp hmem'
      have hD : w.1 ∈ rt.Rset D := by
        rw [congrArg Subtype.val hw]
        exact r.2
      exact False.elim (Finset.disjoint_left.mp (rt.Rset_disjoint_sdiff D) hD hID)

lemma assemble_blockEquiv {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (b : rt.BlockIndex D) (hb1 : b ≠ Sum.inr r1) (hb2 : b ≠ Sum.inr r2) :
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)
        (rt.assemble hU r1 r2 x g rdata).1.2) b =
      g ⟨b, hb1, hb2⟩ := by
  classical
  unfold assemble
  simp only [Equiv.apply_symm_apply]
  rw [dif_neg hb1, dif_neg hb2]

lemma assemble_root_apply {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (w : ↥rt.R)
    (hb1 : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w ≠
      Sum.inr r1)
    (hb2 : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w ≠
      Sum.inr r2) :
    (rt.assemble hU r1 r2 x g rdata).1.2 w =
      (g ⟨LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w,
          hb1, hb2⟩)
        ⟨w, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w⟩ := by
  classical
  let b := LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w
  have hmem : w ∈ rt.rootBlockIndex D b :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w
  have hsymm : (rt.assemble hU r1 r2 x g rdata).1.2 w =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)
        (rt.assemble hU r1 r2 x g rdata).1.2) b ⟨w, hmem⟩ := by
    calc
      (rt.assemble hU r1 r2 x g rdata).1.2 w
          = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)).symm
              (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D)
                (rt.assemble hU r1 r2 x g rdata).1.2) w := by
                rw [Equiv.symm_apply_apply]
      _ = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)
              (rt.assemble hU r1 r2 x g rdata).1.2) b ⟨w, hmem⟩ := by
                rw [LeafCondition.blockEquiv_symm_apply]
  rw [hsymm]
  have hblock : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)
      (rt.assemble hU r1 r2 x g rdata).1.2) b = g ⟨b, hb1, hb2⟩ :=
    rt.assemble_blockEquiv hU r1 r2 x g rdata b hb1 hb2
  rw [hblock]

lemma phaseCoords_assemble_indep {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata1 rdata2 : rt.ResampleData U Uset yI) :
    rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata1).1 =
      rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata2).1 := by
  classical
  funext s
  cases s with
  | inl d =>
      rfl
  | inr r =>
      let w : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩
      have hID : w.1 ∈ rt.Rset (rt.I \ D) := r.2
      have hb1 : LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w ≠ Sum.inr r1 :=
        rt.blockOf_rootBlockIndex_not_inr w hID r1
      have hb2 : LeafCondition.blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w ≠ Sum.inr r2 :=
        rt.blockOf_rootBlockIndex_not_inr w hID r2
      have h1 := rt.assemble_root_apply hU r1 r2 x g rdata1 w hb1 hb2
      have h2 := rt.assemble_root_apply hU r1 r2 x g rdata2 w hb1 hb2
      change (rt.assemble hU r1 r2 x g rdata1).1.2 w =
        (rt.assemble hU r1 r2 x g rdata2).1.2 w
      rw [h1, h2]

lemma localW_assemble_eq_fOf {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.localW Uset (rt.assemble hU r1 r2 x g rdata).1 =
      rt.fOf hU r1 r2 g := by
  classical
  let w : ↥rt.R → U := (rt.assemble hU r1 r2 x g rdata).1.2
  have hb1 : (Sum.inl ⟨Uset, hU⟩ : rt.BlockIndex D) ≠ Sum.inr r1 := by simp
  have hb2 : (Sum.inl ⟨Uset, hU⟩ : rt.BlockIndex D) ≠ Sum.inr r2 := by simp
  have hblock := rt.assemble_blockEquiv hU r1 r2 x g rdata
    (Sum.inl ⟨Uset, hU⟩) hb1 hb2
  have hblock' : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w) (Sum.inl ⟨Uset, hU⟩) =
      g (rt.oldBlockIdx hU r1 r2) := by
    change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w) (Sum.inl ⟨Uset, hU⟩) =
      g ⟨Sum.inl ⟨Uset, hU⟩, by simp, by simp⟩
    exact hblock
  have hiff := (rt.restrictW_eq_iff_blockEquiv D hU w
    (rt.fOf hU r1 r2 g)).mpr ?_
  · exact hiff
  · rw [hblock']
    exact ((rt.rootBlockFunEquiv (U := U) Uset).apply_symm_apply
      (g (rt.oldBlockIdx hU r1 r2))).symm

lemma assemble_fst_fst {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.assemble hU r1 r2 x g rdata).1.1 = x := rfl

lemma assemble_snd {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    (rt.assemble hU r1 r2 x g rdata).2 = rdata.1 := rfl

lemma extendedKernel_eq_resamplingLaw_of_pos {D : Finset V} {Uset : Finset V}
    {yI : ↥rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩
        rt.eventXy yI (rt.bOf hyB x))) :
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g =
      rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF := by
  change (let f : ↥(rt.Rset Uset) → U := rt.fOf hU r1 r2 g
          let b : U := rt.bOf hyB x
          if hF' : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
              (rt.eventW D hU f ∩ rt.eventXy yI b) then
            rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB f b hF'
          else
            rt.defaultResamplingLaw B hn Uset yI) =
    rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF
  rw [dif_pos hF]

lemma localTest_nonneg {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) :
    0 ≤ rt.localTest h D hDI l J zJ := by
  change 0 ≤ h J.1 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)
  exact (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).1

lemma acceptanceProductOfInner_nonneg {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U) :
    0 ≤ rt.acceptanceProductOfInner B hpos D hDI K h l x := by
  classical
  change 0 ≤ ∏ J : ↥(rt.components D),
    rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI x).2 J)
  apply Finset.prod_nonneg
  intro J _
  exact rt.localTest_nonneg B h hsupp l J _

lemma localTest_le_one {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) :
    rt.localTest h D hDI l J zJ ≤ 1 := by
  change h J.1 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) ≤ 1
  exact (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).2.1

lemma acceptanceProduct_le_one {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (ω : rt.Sample U) :
    rt.acceptanceProduct B hpos D hDI K h l ω ≤ 1 := by
  classical
  change (∏ J : ↥(rt.components D),
    rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) ≤ 1
  apply prod_le_one_of_nonneg_le_one (s := Finset.univ)
  · intro J _
    exact rt.localTest_nonneg B h hsupp l J _
  · intro J _
    exact rt.localTest_le_one B h hsupp l J _

lemma acceptanceProductOfInner_le_one {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U) :
    rt.acceptanceProductOfInner B hpos D hDI K h l x ≤ 1 := by
  classical
  change (∏ J : ↥(rt.components D),
    rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI x).2 J)) ≤ 1
  apply prod_le_one_of_nonneg_le_one (s := Finset.univ)
  · intro J _
    exact rt.localTest_nonneg B h hsupp l J _
  · intro J _
    exact rt.localTest_le_one B h hsupp l J _

lemma blockEquiv_apply_root_eq_of_blockOf_eq {D : Finset V}
    (w : ↥rt.R → U) (w0 : ↥rt.R) {J : ↥(rt.components D)}
    (hJ : LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w0 =
      Sum.inl J)
    (hmem : w0 ∈ rt.rootBlockIndex D (Sum.inl J)) :
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w)
        (LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w0)
        ⟨w0, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w0⟩ =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) (Sum.inl J) ⟨w0, hmem⟩ := by
  classical
  let b := LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) w0
  have hb : b = Sum.inl J := hJ
  change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D) w) b
      ⟨w0, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w0⟩ = _
  subst b
  rfl

lemma phaseCoords_eq_of_inl_eq {D : Finset V} {hDI : D ⊆ rt.I}
    (x : ↥rt.I → U) {w w' : ↥rt.R → U}
    (h : ∀ J : ↥(rt.components D),
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w) (Sum.inl J) =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D) w') (Sum.inl J)) :
    rt.phaseCoords D hDI (x, w) = rt.phaseCoords D hDI (x, w') := by
  classical
  funext s
  cases s with
  | inl d => rfl
  | inr r =>
      let w0 : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩
      have hID : w0.1 ∈ rt.Rset (rt.I \ D) := r.2
      obtain ⟨J, hJ⟩ := rt.blockOf_rootBlockIndex_eq_inl w0 hID
      have hmem : w0 ∈ rt.rootBlockIndex D (Sum.inl J) := by
        rw [← hJ]
        exact LeafCondition.mem_blockOf (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w0
      have hw : w w0 = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w) (Sum.inl J) ⟨w0, hmem⟩ := by
        calc
          w w0 = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)).symm
              (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D) w) w0 := by
                rw [Equiv.symm_apply_apply]
          _ = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D) w)
                (LeafCondition.blockOf (rt.rootBlockIndex D)
                  (rt.exists_unique_rootBlock D) w0)
                ⟨w0, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
                  (rt.exists_unique_rootBlock D) w0⟩ := by
                rw [LeafCondition.blockEquiv_symm_apply]
          _ = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D) w) (Sum.inl J) ⟨w0, hmem⟩ :=
                rt.blockEquiv_apply_root_eq_of_blockOf_eq w w0 hJ hmem
      have hw' : w' w0 = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w') (Sum.inl J) ⟨w0, hmem⟩ := by
        calc
          w' w0 = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)).symm
              (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D) w') w0 := by
                rw [Equiv.symm_apply_apply]
          _ = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D) w')
                (LeafCondition.blockOf (rt.rootBlockIndex D)
                  (rt.exists_unique_rootBlock D) w0)
                ⟨w0, LeafCondition.mem_blockOf (rt.rootBlockIndex D)
                  (rt.exists_unique_rootBlock D) w0⟩ := by
                rw [LeafCondition.blockEquiv_symm_apply]
          _ = (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
                (rt.exists_unique_rootBlock D) w') (Sum.inl J) ⟨w0, hmem⟩ :=
                rt.blockEquiv_apply_root_eq_of_blockOf_eq w' w0 hJ hmem
      change w w0 = w' w0
      rw [hw, hw', h J]

lemma phaseCoords_blockEquiv_symm_eq_assemble {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (f : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (hf : ∀ b : rt.OtherBlockIndex D r1 r2, f b.1 = g b)
    (rdata0 : rt.ResampleData U Uset yI) :
    rt.phaseCoords D hDI
        (x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm f) =
      rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  have h : ∀ J : ↥(rt.components D),
      (e ((x, e.symm f).2)) (Sum.inl J) =
      (e ((rt.assemble hU r1 r2 x g rdata0).1.2)) (Sum.inl J) := by
    intro J
    change (e (e.symm f)) (Sum.inl J) =
      (e ((rt.assemble hU r1 r2 x g rdata0).1.2)) (Sum.inl J)
    rw [e.apply_symm_apply]
    have hb1 : (Sum.inl J : rt.BlockIndex D) ≠ Sum.inr r1 := by simp
    have hb2 : (Sum.inl J : rt.BlockIndex D) ≠ Sum.inr r2 := by simp
    rw [hf ⟨Sum.inl J, hb1, hb2⟩]
    exact (rt.assemble_blockEquiv hU r1 r2 x g rdata0 (Sum.inl J) hb1 hb2).symm
  exact rt.phaseCoords_eq_of_inl_eq (hDI := hDI) x h

lemma phaseCoords_blockEquiv_eq_assemble {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U) (w : ↥rt.R → U)
    (rdata0 : rt.ResampleData U Uset yI) :
    rt.phaseCoords D hDI (x, w) =
      rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x
          (fun b : rt.OtherBlockIndex D r1 r2 =>
            (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D) w) b.1) rdata0).1 := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  have h := rt.phaseCoords_blockEquiv_symm_eq_assemble (hDI := hDI) hU r1 r2 x
    (e w) (fun b : rt.OtherBlockIndex D r1 r2 => (e w) b.1) (fun b => rfl) rdata0
  simpa [e, e.symm_apply_apply] using h

lemma extendedAcceptedMass_eq_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S : Finset (rt.ExtSample U Uset yI)) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l S =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            ∑ rdata : rt.ResampleData U Uset yI,
              (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                huU hyB r1 r2 hn x g).mass rdata *
              (if rt.assemble hU r1 r2 x g rdata ∈ S then
                rt.acceptanceProduct B hpos D hDI K h l
                  (rt.assemble hU r1 r2 x g rdata).1 else 0) := by
  classical
  let acc : rt.ExtSample U Uset yI → ℝ := fun s =>
    rt.acceptanceProduct B hpos D hDI K h l s.1
  let K1 : (↥rt.I → U) → FinProb (rt.ExtSample U Uset yI) := fun x =>
    FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2)
      (fun g =>
        FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
          (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn x g))
  have hlaw : rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU
      hyB r1 r2 hn = FinProb.bind (rt.innerLaw B hpos hE) K1 := rfl
  change (∑ s ∈ S,
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).mass s * acc s) = _
  rw [hlaw]
  rw [FinProb.bind_acceptedSum (p := rt.innerLaw B hpos hE) (K := K1)
    (g := acc) (S := S)]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  let K2 : ((b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) → FinProb (rt.ExtSample U Uset yI) :=
    fun g =>
      FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g)
  change (∑ s ∈ S,
      (FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2) K2).mass s * acc s) = _
  rw [FinProb.bind_acceptedSum (p := rt.otherBlockLaw B hpos D K x r1 r2)
    (K := K2) (g := acc) (S := S)]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  let asm : rt.ResampleData U Uset yI → rt.ExtSample U Uset yI :=
    fun rdata => rt.assemble hU r1 r2 x g rdata
  let Kx : FinProb (rt.ResampleData U Uset yI) :=
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g
  change (∑ s ∈ S, (Kx.map asm).mass s * acc s) = _
  exact FinProb.map_acceptedSum (L := Kx) (f := asm) (g := acc) (S := S)

noncomputable def liftedFiber (D : Finset V) (hDI : D ⊆ rt.I)
    (Uset : Finset V) (yI : ↥rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s => rt.phaseCoords D hDI s.1 = l)

noncomputable def liftedPhaseGoodEvent {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ) :
    Finset (rt.ExtSample U Uset yI) :=
  Finset.univ.filter (fun s =>
    s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ ∧
    s.1 ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε)

lemma mem_liftedFiber {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {s : rt.ExtSample U Uset yI} :
    s ∈ rt.liftedFiber D hDI Uset yI l ↔ rt.phaseCoords D hDI s.1 = l := by
  simp [liftedFiber]

lemma mem_liftedPhaseGoodEvent {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {s : rt.ExtSample U Uset yI} :
    s ∈ rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ↔
      s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ ∧
      s.1 ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε := by
  simp [liftedPhaseGoodEvent]

lemma liftedFiber_disjoint {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V} {yI : ↥rt.I}
    {l l' : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} (hne : l ≠ l') :
    Disjoint (rt.liftedFiber D hDI Uset yI l)
      (rt.liftedFiber D hDI Uset yI l') := by
  classical
  apply Finset.disjoint_left.mpr
  intro s hs hs'
  rw [rt.mem_liftedFiber] at hs hs'
  exact hne (hs.symm.trans hs')

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_liftedFiber
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (rt.liftedFiber D hDI Uset yI l) =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0) := by
  classical
  rw [rt.extendedAcceptedMass_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let C : ℝ :=
    if rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l then
      rt.acceptanceProductOfInner B hpos D hDI K h l x else 0
  have hconst : ∀ rdata : rt.ResampleData U Uset yI,
      (if rt.assemble hU r1 r2 x g rdata ∈ rt.liftedFiber D hDI Uset yI l then
        rt.acceptanceProduct B hpos D hDI K h l
          (rt.assemble hU r1 r2 x g rdata).1 else 0) = C := by
    intro rdata
    have hcoords := rt.phaseCoords_assemble_indep (hDI := hDI) hU r1 r2 x g rdata rdata0
    have hmem : rt.assemble hU r1 r2 x g rdata ∈
        rt.liftedFiber D hDI Uset yI l ↔
        rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 = l := by
      simp [liftedFiber]
    have hacc : rt.acceptanceProduct B hpos D hDI K h l
        (rt.assemble hU r1 r2 x g rdata).1 =
        rt.acceptanceProductOfInner B hpos D hDI K h l x := by
      change rt.acceptanceProduct B hpos D hDI K h l
        (x, (rt.assemble hU r1 r2 x g rdata).1.2) = _
      exact rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x _
    by_cases hc : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 = l
    · have hc0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l := by
        rw [← hcoords]
        exact hc
      simp [hmem, hc, C, hc0, hacc]
    · have hc0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 ≠ l := by
        intro hc0
        apply hc
        rw [hcoords]
        exact hc0
      simp [hmem, hc, C, hc0]
  have hsum_rdata : (∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata *
          (if rt.assemble hU r1 r2 x g rdata ∈ rt.liftedFiber D hDI Uset yI l then
            rt.acceptanceProduct B hpos D hDI K h l
              (rt.assemble hU r1 r2 x g rdata).1 else 0)) =
      ∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata * C := by
    apply Finset.sum_congr rfl
    intro rdata _
    rw [hconst rdata]
  rw [hsum_rdata, ← Finset.sum_mul,
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).sum_mass, one_mul]

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_comparison_eq_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (rdata0 : rt.ResampleData U Uset yI)
    {ε : ℝ} :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            ((if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) *
              rt.acceptanceProductOfInner B hpos D hDI K h l x *
              (∑ rdata : rt.ResampleData U Uset yI,
                (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 hn x g).mass rdata *
                  (if rt.assemble hU r1 r2 x g rdata ∈
                      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
                    then 1 else 0))) := by
  classical
  rw [rt.extendedAcceptedMass_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let I : ℝ :=
    if rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0
  let A : ℝ := rt.acceptanceProductOfInner B hpos D hDI K h l x
  have hconst : ∀ rdata : rt.ResampleData U Uset yI,
      (if rt.assemble hU r1 r2 x g rdata ∈
          rt.liftedFiber D hDI Uset yI l ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then
        rt.acceptanceProduct B hpos D hDI K h l
          (rt.assemble hU r1 r2 x g rdata).1 else 0) =
      I * A * (if rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then 1 else 0) := by
    intro rdata
    have hcoords := rt.phaseCoords_assemble_indep (hDI := hDI) hU r1 r2 x g rdata rdata0
    have hmemF : rt.assemble hU r1 r2 x g rdata ∈ rt.liftedFiber D hDI Uset yI l ↔
        rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 = l := by
      simp [liftedFiber]
    have hacc : rt.acceptanceProduct B hpos D hDI K h l
        (rt.assemble hU r1 r2 x g rdata).1 = A := by
      change rt.acceptanceProduct B hpos D hDI K h l
        (x, (rt.assemble hU r1 r2 x g rdata).1.2) = _
      exact rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x _
    by_cases hc : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 = l
    · have hc0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l := by
        rw [← hcoords]
        exact hc
      have hI : I = 1 := by simp [I, hc0]
      by_cases hcomp : rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
      · have hmem : rt.assemble hU r1 r2 x g rdata ∈
            rt.liftedFiber D hDI Uset yI l ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε :=
          Finset.mem_inter.mpr ⟨hmemF.mpr hc, hcomp⟩
        simp [hmem, hcomp, hI, hacc]
      · have hmem : rt.assemble hU r1 r2 x g rdata ∉
            rt.liftedFiber D hDI Uset yI l ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε := by
          intro hmem
          exact hcomp (Finset.mem_inter.mp hmem).2
        simp [hmem, hcomp, hI]
    · have hc0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 ≠ l := by
        intro hc0
        apply hc
        rw [hcoords]
        exact hc0
      have hI : I = 0 := by simp [I, hc0]
      have hmemF' : rt.assemble hU r1 r2 x g rdata ∉ rt.liftedFiber D hDI Uset yI l := by
        rw [hmemF]
        exact hc
      have hmem : rt.assemble hU r1 r2 x g rdata ∉
          rt.liftedFiber D hDI Uset yI l ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε := by
        intro hmem
        exact hmemF' (Finset.mem_inter.mp hmem).1
      simp [hmem, hI]
  have hsum_rdata : (∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata *
          (if rt.assemble hU r1 r2 x g rdata ∈
              rt.liftedFiber D hDI Uset yI l ∩
              rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then
            rt.acceptanceProduct B hpos D hDI K h l
              (rt.assemble hU r1 r2 x g rdata).1 else 0)) =
      ∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata *
          (I * A * (if rt.assemble hU r1 r2 x g rdata ∈
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro rdata _
    rw [hconst rdata]
  rw [hsum_rdata]
  have hfactor : (∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata *
          (I * A * (if rt.assemble hU r1 r2 x g rdata ∈
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then 1 else 0))) =
      I * A * (∑ rdata : rt.ResampleData U Uset yI,
        (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn x g).mass rdata *
          (if rt.assemble hU r1 r2 x g rdata ∈
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then 1 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro rdata _
    ring
  rw [hfactor]

lemma rootLaw_phaseCoords_sum {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (rdata0 : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    (∑ w : ↥rt.R → U,
        (rt.rootLaw B hpos D K x).mass w *
          (if rt.phaseCoords D hDI (x, w) = l then 1 else 0)) =
      ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
          (if rt.phaseCoords D hDI
              (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  let P := FinProb.pi (rt.blockDist B hpos D K x)
  let i : rt.BlockIndex D := Sum.inr r1
  let j : rt.BlockIndex D := Sum.inr r2
  have hij : i ≠ j := by
    intro h
    exact h12 (by simpa [i, j] using h)
  let F : ((b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j}) →
      ↥(rt.rootBlockIndex D b.1) → U) → ℝ :=
    fun g => if rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l
      then 1 else 0
  have hroot : ∀ w : ↥rt.R → U,
      (rt.rootLaw B hpos D K x).mass w = P.mass (e w) := by
    intro w
    have hmap := congrArg (fun q : FinProb (∀ b : rt.BlockIndex D,
        ↥(rt.rootBlockIndex D b) → U) => q.mass (e w))
      (rt.rootLaw_map_blockEquiv B hpos D K x)
    rw [← hmap]
    rw [FinProb.map_equiv_mass]
    rw [e.symm_apply_apply]
  have hreindex :
      (∑ w : ↥rt.R → U,
        (rt.rootLaw B hpos D K x).mass w *
          (if rt.phaseCoords D hDI (x, w) = l then 1 else 0)) =
      ∑ f : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U,
        P.mass f * F (fun b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} => f b.1) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro w
    rw [hroot w]
    have hpc := rt.phaseCoords_blockEquiv_eq_assemble (hDI := hDI) hU r1 r2 x w rdata0
    simp only [F]
    rw [hpc]
  have hpi := FinProb.pi_sum_complement (p := rt.blockDist B hpos D K x)
    (i := i) (j := j) hij F
  have hlast :
      (∑ g : (b : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j}) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (FinProb.pi (fun k : {b : rt.BlockIndex D // b ≠ i ∧ b ≠ j} =>
          rt.blockDist B hpos D K x k.1)).mass g * F g) =
      ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g * F g := rfl
  exact hreindex.trans (hpi.trans hlast)

lemma acceptedMass_phaseFiber_eq_xw {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) =
      ∑ x : ↥rt.I → U, ∑ w : ↥rt.R → U,
        if rt.phaseCoords D hDI (x, w) = l then
          (rt.innerLaw B hpos hE).mass x *
            (rt.rootLaw B hpos D K x).mass w *
            rt.acceptanceProductOfInner B hpos D hDI K h l x
        else 0 := by
  classical
  change (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω) = _
  rw [show rt.phaseFiber D hDI l =
      Finset.univ.filter (fun ω => rt.phaseCoords D hDI ω = l) from rfl,
    Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hc : rt.phaseCoords D hDI (x, w) = l
  · have hinner : (rt.innerPhaseLaw B hpos hE D K).mass (x, w) =
        (rt.innerLaw B hpos hE).mass x * (rt.rootLaw B hpos D K x).mass w := by
      change (rt.phaseLaw B hpos D K (rt.innerLaw B hpos hE)).mass (x, w) = _
      exact rt.phaseLaw_mass B hpos D K (rt.innerLaw B hpos hE) x w
    simp only [hc, if_true]
    rw [hinner, rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x w]
  · simp [hc]

lemma acceptedMass_phaseFiber_eq_oldDataSum {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    {Uset : Finset V} {yI : ↥rt.I} (hU : Uset ∈ rt.components D)
    (rdata0 : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) =
      ∑ x : ↥rt.I → U, (rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0) := by
  classical
  rw [rt.acceptedMass_phaseFiber_eq_xw]
  apply Finset.sum_congr rfl
  intro x _
  let A : ℝ := (rt.innerLaw B hpos hE).mass x
  let C : ℝ := rt.acceptanceProductOfInner B hpos D hDI K h l x
  have hx :
      (∑ w : ↥rt.R → U,
        if rt.phaseCoords D hDI (x, w) = l then
          A * (rt.rootLaw B hpos D K x).mass w * C
        else 0) =
      A * (C * ∑ w : ↥rt.R → U,
        (rt.rootLaw B hpos D K x).mass w *
          (if rt.phaseCoords D hDI (x, w) = l then 1 else 0)) := by
    have hterm : ∀ w : ↥rt.R → U,
        (if rt.phaseCoords D hDI (x, w) = l then
          A * (rt.rootLaw B hpos D K x).mass w * C
        else 0) =
        A * (C * ((rt.rootLaw B hpos D K x).mass w *
          (if rt.phaseCoords D hDI (x, w) = l then 1 else 0))) := by
      intro w
      by_cases hc : rt.phaseCoords D hDI (x, w) = l
      · simp only [hc, if_true]
        ring
      · simp [hc]
    calc
      (∑ w : ↥rt.R → U,
          if rt.phaseCoords D hDI (x, w) = l then
            A * (rt.rootLaw B hpos D K x).mass w * C
          else 0)
          = ∑ w : ↥rt.R → U,
              A * (C * ((rt.rootLaw B hpos D K x).mass w *
                (if rt.phaseCoords D hDI (x, w) = l then 1 else 0))) := by
            apply Finset.sum_congr rfl
            intro w _
            exact hterm w
      _ = A * ∑ w : ↥rt.R → U,
              C * ((rt.rootLaw B hpos D K x).mass w *
                (if rt.phaseCoords D hDI (x, w) = l then 1 else 0)) := by
            rw [← Finset.mul_sum]
      _ = A * (C * ∑ w : ↥rt.R → U,
              (rt.rootLaw B hpos D K x).mass w *
                (if rt.phaseCoords D hDI (x, w) = l then 1 else 0)) := by
            rw [← Finset.mul_sum]
  rw [hx]
  have hroot := rt.rootLaw_phaseCoords_sum (D := D) (hDI := hDI)
    B hpos K x r1 r2 h12 hU rdata0 l
  rw [hroot]
  have hC :
      C * (∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
          (if rt.phaseCoords D hDI
              (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0)) =
      ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
          ↥(rt.rootBlockIndex D b.1) → U,
        (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
          (if rt.phaseCoords D hDI
              (rt.assemble hU r1 r2 x g rdata0).1 = l then C else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x g rdata0).1 = l
    · simp only [hg, if_true]
      ring
    · simp [hg]
  rw [hC]

lemma extendedAcceptedMass_liftedFiber_eq_acceptedMass {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ) (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (rt.liftedFiber D hDI Uset yI l) =
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  rw [rt.extendedAcceptedMass_liftedFiber]
  exact (rt.acceptedMass_phaseFiber_eq_oldDataSum (D := D) (hDI := hDI)
    B hpos hE K h r1 r2 h12 hU rdata0 l).symm

lemma sigma_bound_of_good_phaseCoords {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {ω ω' : rt.Sample U}
    (hcoords : rt.phaseCoords D hDI ω' = rt.phaseCoords D hDI ω)
    (hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε) :
    ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI
      (rt.localW Uset ω') (ω'.1 yI) := by
  have hgood := rt.good_implies_sigma_ge B hpos hE D K hU yI hyB h τ ε ω hωgood
  obtain ⟨hW, hXy, _⟩ :=
    rt.localData_eq_of_phaseCoords_eq D hDI hU yI hyB hcoords.symm
  rw [hW, hXy]
  exact hgood

lemma assemble_mem_comparisonEvent_iff {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    (ω : rt.Sample U)
    (hcoords : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata).1 =
      rt.phaseCoords D hDI ω)
    (hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε) :
    (rt.assemble hU r1 r2 x g rdata ∈
        rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ↔
      rdata ∈ rt.resampleComparisonEvent B hpos hE D K hU yI
        (rt.fOf hU r1 r2 g) (rt.bOf hyB x) (rt.zOnB Uset yI.1 x) := by
  classical
  have hsig := rt.sigma_bound_of_good_phaseCoords (D := D) (hDI := hDI)
    B hpos hE K hU yI hyB h τ ε hcoords hωgood
  have hf := rt.localW_assemble_eq_fOf hU r1 r2 x g rdata
  rcases rdata with ⟨o, a1, a2⟩
  cases o with
  | none =>
      rw [rt.mem_comparisonEvent_iff
        (B := B) (hpos := hpos) (hE := hE) (D := D) (K := K)
        (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (ε := ε)
        (s := rt.assemble hU r1 r2 x g (none, a1, a2))]
      rw [rt.mem_resampleComparisonEvent_iff
        (B := B) (hpos := hpos) (hE := hE) (D := D) (K := K)
        (hU := hU) (yI := yI) (f := rt.fOf hU r1 r2 g) (b := rt.bOf hyB x)
        (z := rt.zOnB Uset yI.1 x) (p := (none, a1, a2))]
      rw [rt.assemble_snd hU r1 r2 x g (none, a1, a2)]
  | some z' =>
      rw [rt.mem_comparisonEvent_iff
        (B := B) (hpos := hpos) (hE := hE) (D := D) (K := K)
        (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (ε := ε)
        (s := rt.assemble hU r1 r2 x g (some z', a1, a2))]
      rw [rt.mem_resampleComparisonEvent_iff
        (B := B) (hpos := hpos) (hE := hE) (D := D) (K := K)
        (hU := hU) (yI := yI) (f := rt.fOf hU r1 r2 g) (b := rt.bOf hyB x)
        (z := rt.zOnB Uset yI.1 x) (p := (some z', a1, a2))]
      have hx' : (rt.assemble hU r1 r2 x g (some z', a1, a2)).1.1 = x :=
        rt.assemble_fst_fst hU r1 r2 x g (some z', a1, a2)
      have ho' : (rt.assemble hU r1 r2 x g (some z', a1, a2)).2 = some z' :=
        rt.assemble_snd hU r1 r2 x g (some z', a1, a2)
      have hf' : rt.localW Uset (rt.assemble hU r1 r2 x g (some z', a1, a2)).1 =
          rt.fOf hU r1 r2 g := hf
      have hb : (rt.assemble hU r1 r2 x g (some z', a1, a2)).1.1 yI =
          rt.bOf hyB x := by
        rw [hx']
        exact congrArg x (Subtype.ext rfl)
      have hsig' : ε / (B.n : ℝ) ≤
          rt.sigma B hpos hE D K hU yI (rt.fOf hU r1 r2 g) (rt.bOf hyB x) := by
        rw [hf', hb] at hsig
        exact hsig
      simp only [ho', hx', hf'] at *
      change (rt.theta B hpos hE D K hU yI (rt.fOf hU r1 r2 g)
            (rt.zOnB Uset yI.1 x) (rt.bOf hyB x) ≤
          rt.theta B hpos hE D K hU yI (rt.fOf hU r1 r2 g)
            z' (rt.bOf hyB x) ∧
        ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI
          (rt.fOf hU r1 r2 g) (rt.bOf hyB x)) ↔
        rt.theta B hpos hE D K hU yI (rt.fOf hU r1 r2 g)
            (rt.zOnB Uset yI.1 x) (rt.bOf hyB x) ≤
          rt.theta B hpos hE D K hU yI (rt.fOf hU r1 r2 g)
            z' (rt.bOf hyB x)
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, hsig'⟩

lemma extendedKernel_comparison_prob_ge {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (ω : rt.Sample U)
    {ε : ℝ} (hε : 0 < ε)
    (hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ)
    (hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε)
    (hcoords0 : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 =
      rt.phaseCoords D hDI ω) :
    ε ≤ ∑ rdata : rt.ResampleData U Uset yI,
      (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g).mass rdata *
        (if rt.assemble hU r1 r2 x g rdata ∈
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then 1 else 0) := by
  classical
  let s0 : rt.ExtSample U Uset yI := rt.assemble hU r1 r2 x g rdata0
  have hf0 : rt.localW Uset s0.1 = rt.fOf hU r1 r2 g :=
    rt.localW_assemble_eq_fOf hU r1 r2 x g rdata0
  have hx0 : s0.1.1 = x := rt.assemble_fst_fst hU r1 r2 x g rdata0
  have hb0 : s0.1.1 yI = rt.bOf hyB x := by
    rw [hx0]
    exact congrArg x (Subtype.ext rfl)
  have hz0 : rt.zOnB Uset yI.1 s0.1.1 = rt.zOnB Uset yI.1 x := by rw [hx0]
  have hs0_phase : s0.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
    rt.phaseEvent_of_phaseCoords_eq B hpos hE D hDI K h τ hcoords0.symm hωphase
  have hs0_good : s0.1 ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
    (rt.goodEvent_iff_of_phaseCoords_eq B hpos hE D hDI K hU yI hyB h τ ε
      hcoords0.symm).mp hωgood
  obtain ⟨hF0, hbound0⟩ := rt.good_implies_resampling_comparison_ge
    B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB hε s0.1 hs0_phase hs0_good
  let f0 := rt.fOf hU r1 r2 g
  let b0 := rt.bOf hyB x
  let z0 := rt.zOnB Uset yI.1 x
  have hF0' : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f0 ∩ rt.eventXy yI b0) := by
    simpa [f0, b0, hf0, hb0] using hF0
  have hbound : ε ≤
      (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f0 b0 hF0').prob
        (rt.resampleComparisonEvent B hpos hE D K hU yI f0 b0 z0) := by
    simpa [f0, b0, z0, hf0, hb0, hz0] using hbound0
  let C := rt.resampleComparisonEvent B hpos hE D K hU yI f0 b0 z0
  have hK : rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g =
      rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f0 b0 hF0' :=
    rt.extendedKernel_eq_resamplingLaw_of_pos (D := D) (Uset := Uset) (yI := yI)
      B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn x g hF0'
  have hiff : ∀ rdata : rt.ResampleData U Uset yI,
      (rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) ↔ rdata ∈ C := by
    intro rdata
    have hcoords_rdata : rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x g rdata).1 = rt.phaseCoords D hDI ω :=
      (rt.phaseCoords_assemble_indep (hDI := hDI) hU r1 r2 x g rdata rdata0).trans hcoords0
    exact rt.assemble_mem_comparisonEvent_iff (D := D) (hDI := hDI)
      B hpos hE K hU uI yI huU hyB r1 r2 x g rdata h τ ε ω hcoords_rdata hωgood
  rw [hK]
  simp_rw [hiff]
  have hsumC : (∑ rdata : rt.ResampleData U Uset yI,
      (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f0 b0 hF0').mass rdata *
        (if rdata ∈ C then 1 else 0)) =
      (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f0 b0 hF0').prob C := by
    rw [FinProb.prob]
    have h1 : (∑ rdata : rt.ResampleData U Uset yI,
        (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          f0 b0 hF0').mass rdata *
          (if rdata ∈ C then 1 else 0)) =
        ∑ rdata : rt.ResampleData U Uset yI,
          if rdata ∈ C then
            (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
              f0 b0 hF0').mass rdata else 0 := by
      apply Finset.sum_congr rfl
      intro rdata _
      by_cases hc : rdata ∈ C <;> simp [hc]
    rw [h1, ← Finset.sum_filter]
    have hset : Finset.univ.filter (fun rdata : rt.ResampleData U Uset yI =>
        rdata ∈ C) = C := by
      ext rdata
      simp
    rw [hset]
  rw [hsumC]
  exact hbound

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_comparison_ge_fiber {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    (ω : rt.Sample U) {ε : ℝ} (hε : 0 < ε)
    (hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ)
    (hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε) :
    ε * rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn (rt.phaseCoords D hDI ω)
          (rt.liftedFiber D hDI Uset yI (rt.phaseCoords D hDI ω)) ≤
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn (rt.phaseCoords D hDI ω)
        (rt.liftedFiber D hDI Uset yI (rt.phaseCoords D hDI ω) ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) := by
  classical
  let l := rt.phaseCoords D hDI ω
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  rw [rt.extendedAcceptedMass_liftedFiber (rdata0 := rdata0),
    rt.extendedAcceptedMass_comparison_eq_sum (rdata0 := rdata0) (ε := ε)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hAx : 0 ≤ (rt.innerLaw B hpos hE).mass x :=
    (rt.innerLaw B hpos hE).nonneg x
  rw [show ε * ((rt.innerLaw B hpos hE).mass x *
        ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)) =
      (rt.innerLaw B hpos hE).mass x *
        (ε * ∑ g : (b : rt.OtherBlockIndex D r1 r2) →
            ↥(rt.rootBlockIndex D b.1) → U,
          (rt.otherBlockLaw B hpos D K x r1 r2).mass g *
            (if rt.phaseCoords D hDI
                (rt.assemble hU r1 r2 x g rdata0).1 = l then
              rt.acceptanceProductOfInner B hpos D hDI K h l x else 0)) by ring]
  apply mul_le_mul_of_nonneg_left _ hAx
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  let G : ℝ := (rt.otherBlockLaw B hpos D K x r1 r2).mass g
  let Acc : ℝ := rt.acceptanceProductOfInner B hpos D hDI K h l x
  let P : ℝ := ∑ rdata : rt.ResampleData U Uset yI,
    (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn x g).mass rdata *
      (if rt.assemble hU r1 r2 x g rdata ∈
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε then 1 else 0)
  have hG : 0 ≤ G := (rt.otherBlockLaw B hpos D K x r1 r2).nonneg g
  have hAcc : 0 ≤ Acc :=
    rt.acceptanceProductOfInner_nonneg B hpos K h hsupp l x
  change ε * (G * (if rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x g rdata0).1 = l then Acc else 0)) ≤
    G * ((if rt.phaseCoords D hDI
        (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) * Acc * P)
  by_cases hφ : rt.phaseCoords D hDI (rt.assemble hU r1 r2 x g rdata0).1 = l
  · have hP : ε ≤ P := by
      have hcoords0 : rt.phaseCoords D hDI
          (rt.assemble hU r1 r2 x g rdata0).1 = rt.phaseCoords D hDI ω := by
        simpa [l] using hφ
      exact rt.extendedKernel_comparison_prob_ge (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn rdata0 x g ω
        hε hωphase hωgood hcoords0
    · calc
        ε * (G * (if rt.phaseCoords D hDI
            (rt.assemble hU r1 r2 x g rdata0).1 = l then Acc else 0))
            = G * Acc * ε := by simp [hφ]; ring
        _ ≤ G * Acc * P := mul_le_mul_of_nonneg_left hP (mul_nonneg hG hAcc)
        _ = G * ((if rt.phaseCoords D hDI
            (rt.assemble hU r1 r2 x g rdata0).1 = l then 1 else 0) * Acc * P) := by
              simp [hφ]; ring
  · simp [hφ]

set_option maxHeartbeats 1000000 in
lemma extendedAcceptedMass_goodEvent_comparison_ge {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      ∑ l ∈ (rt.phaseEvent B hpos hE D hDI K h τ ∩
          rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI),
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) := by
  classical
  let Gset := rt.phaseEvent B hpos hE D hDI K h τ ∩
    rt.goodEvent B hpos hE D K hU yI hyB h τ ε
  let Lset := Gset.image (rt.phaseCoords D hDI)
  change ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
    ∑ l ∈ Lset,
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε)
  have hbase_sum : (c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D))) ≤
      ∑ l ∈ Lset, rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    simpa [Lset, Gset] using rt.acceptedMass_goodEvent_ge B hpos hE D hDI K h δ τ c0
      hphase hU yI hyB hε hn
  have hfiber_le : ∀ l ∈ Lset,
      ε * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) := by
    intro l hl
    obtain ⟨ω, hωG, hωl⟩ := Finset.mem_image.mp hl
    have hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
      (Finset.mem_inter.mp hωG).1
    have hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
      (Finset.mem_inter.mp hωG).2
    have hfiber := rt.extendedAcceptedMass_comparison_ge_fiber (D := D) (hDI := hDI)
      B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn rdata0 ω hε
      hωphase hωgood
    rw [hωl] at hfiber
    have hbase := rt.extendedAcceptedMass_liftedFiber_eq_acceptedMass (D := D)
      (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn
      rdata0 l
    rw [hbase] at hfiber
    exact hfiber
  calc
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D))))
        ≤ ε * ∑ l ∈ Lset,
            rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) :=
          mul_le_mul_of_nonneg_left hbase_sum (le_of_lt hε)
    _ = ∑ l ∈ Lset,
          ε * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ l ∈ Lset,
          rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 hn l (rt.liftedFiber D hDI Uset yI l ∩
              rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) :=
          Finset.sum_le_sum hfiber_le

lemma sum_extendedAcceptedMass_le_prob {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (S : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) → Finset (rt.ExtSample U Uset yI))
    (hdisj : (↑L : Set (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).PairwiseDisjoint S) :
    (∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn l (S l)) ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob (L.biUnion S) := by
  classical
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  let E := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn
  change (∑ l ∈ L, ∑ s ∈ S l, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) ≤
    E.prob (L.biUnion S)
  rw [FinProb.prob]
  calc
    (∑ l ∈ L, ∑ s ∈ S l, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1)
        ≤ ∑ l ∈ L, ∑ s ∈ S l, E.mass s := by
          apply Finset.sum_le_sum
          intro l _
          apply Finset.sum_le_sum
          intro s _
          calc
            E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1 ≤ E.mass s * 1 := by
              exact mul_le_mul_of_nonneg_left
                (rt.acceptanceProduct_le_one B hpos K h hsupp l s.1) (E.nonneg s)
            _ = E.mass s := by ring
    _ = ∑ s ∈ L.biUnion S, E.mass s := by
          rw [Finset.sum_biUnion hdisj]

lemma biUnion_liftedFiber_inter_comparison {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ) :
    ((rt.phaseEvent B hpos hE D hDI K h τ ∩
        rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)).biUnion
        (fun l => rt.liftedFiber D hDI Uset yI l ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) =
      rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
        rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε := by
  classical
  let Gset := rt.phaseEvent B hpos hE D hDI K h τ ∩
    rt.goodEvent B hpos hE D K hU yI hyB h τ ε
  let Lset := Gset.image (rt.phaseCoords D hDI)
  let C := rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  change Lset.biUnion (fun l => rt.liftedFiber D hDI Uset yI l ∩ C) =
    rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩ C
  ext s
  constructor
  · intro hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨l, hl, hsl⟩ := hs
    rw [Finset.mem_inter] at hsl
    obtain ⟨hslF, hslC⟩ := hsl
    have hcoord : rt.phaseCoords D hDI s.1 = l := (rt.mem_liftedFiber).mp hslF
    obtain ⟨ω, hωG, hωl⟩ := Finset.mem_image.mp hl
    have hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
      (Finset.mem_inter.mp hωG).1
    have hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
      (Finset.mem_inter.mp hωG).2
    have hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI s.1 :=
      hωl.trans hcoord.symm
    have hs_phase : s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
      rt.phaseEvent_of_phaseCoords_eq B hpos hE D hDI K h τ hcoords hωphase
    have hs_good : s.1 ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
      (rt.goodEvent_iff_of_phaseCoords_eq B hpos hE D hDI K hU yI hyB h τ ε
        hcoords).mp hωgood
    rw [Finset.mem_inter]
    exact ⟨(rt.mem_liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
        h τ ε).mpr ⟨hs_phase, hs_good⟩, hslC⟩
  · intro hs
    rw [Finset.mem_inter] at hs
    obtain ⟨hsG, hsC⟩ := hs
    obtain ⟨hs_phase, hs_good⟩ :=
      (rt.mem_liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
        h τ ε).mp hsG
    let l := rt.phaseCoords D hDI s.1
    have hl : l ∈ Lset := Finset.mem_image.mpr
      ⟨s.1, Finset.mem_inter.mpr ⟨hs_phase, hs_good⟩, rfl⟩
    have hslF : s ∈ rt.liftedFiber D hDI Uset yI l := (rt.mem_liftedFiber).mpr rfl
    rw [Finset.mem_biUnion]
    exact ⟨l, hl, Finset.mem_inter.mpr ⟨hslF, hsC⟩⟩

set_option maxHeartbeats 1000000 in
lemma extendedLaw_liftedPhaseGoodEvent_comparison_prob_ge {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) := by
  classical
  let Lset := (rt.phaseEvent B hpos hE D hDI K h τ ∩
      rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)
  let C := rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let S : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) → Finset (rt.ExtSample U Uset yI) :=
    fun l => rt.liftedFiber D hDI Uset yI l ∩ C
  have hsum_lower : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      ∑ l ∈ Lset, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn l (S l) := by
    simpa [Lset, S, C] using
      rt.extendedAcceptedMass_goodEvent_comparison_ge (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0 hε
  have hdisj : (↑Lset : Set (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).PairwiseDisjoint S := by
    intro l _ l' _ hne
    apply Finset.disjoint_left.mpr
    intro s hs hs'
    have hsl : s ∈ rt.liftedFiber D hDI Uset yI l := (Finset.mem_inter.mp hs).1
    have hsl' : s ∈ rt.liftedFiber D hDI Uset yI l' := (Finset.mem_inter.mp hs').1
    exact (Finset.disjoint_left.mp (rt.liftedFiber_disjoint hne) hsl) hsl'
  have hsum_upper : (∑ l ∈ Lset,
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn l (S l)) ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob (Lset.biUnion S) :=
    rt.sum_extendedAcceptedMass_le_prob (D := D) (hDI := hDI)
      B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn Lset S hdisj
  have hunion : Lset.biUnion S =
      rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩ C := by
    simpa [Lset, S, C] using
      rt.biUnion_liftedFiber_inter_comparison (D := D) (hDI := hDI)
        B hpos hE K hU uI yI huU hyB h τ ε
  rw [hunion] at hsum_upper
  exact le_trans hsum_lower hsum_upper

lemma acceptanceEvent_prob_ge_of_collision_bound {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn).prob (rt.nonEmbeddingEvent B Uset yI) ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB) := by
  classical
  let E_law := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn
  let A := rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
    rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let E := rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
  let N := rt.nonEmbeddingEvent B Uset yI
  have hprobA : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      E_law.prob A := by
    simpa [E_law, A] using
      rt.extendedLaw_liftedPhaseGoodEvent_comparison_prob_ge (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0 hε
  have hsub : A \ N ⊆ E := by
    intro s hs
    rw [Finset.mem_sdiff] at hs
    obtain ⟨hsA, hsN⟩ := hs
    rw [Finset.mem_inter] at hsA
    obtain ⟨hsG, hsC⟩ := hsA
    obtain ⟨hs_phase, _⟩ :=
      (rt.mem_liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
        h τ ε).mp hsG
    have hs_emb : rt.IsGlobalEmbedding B s.1 := by
      by_contra hnot
      exact hsN ((rt.mem_nonEmbeddingEvent B).mpr hnot)
    exact (rt.mem_acceptanceEvent B hpos hE K h τ ε hU uI yI huU hyB).mpr
      ⟨hs_phase, hs_emb, hsC⟩
  have hleE : E_law.prob (A \ N) ≤ E_law.prob E := FinProb.prob_mono E_law hsub
  have hleN : E_law.prob (A ∩ N) ≤ E_law.prob N :=
    FinProb.prob_mono E_law (Finset.inter_subset_right)
  have hpart := FinProb.prob_inter_add_prob_sdiff E_law A N
  have hgoal : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
      E_law.prob N ≤ E_law.prob E := by
    linarith
  simpa [E_law, E, N] using hgoal

lemma extendedAcceptedMass_sdiff {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S T : Finset (rt.ExtSample U Uset yI)) :
    rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn l (S \ T) =
      rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn l S -
        rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn l (S ∩ T) := by
  classical
  let E := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn
  change (∑ s ∈ S \ T, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) =
    (∑ s ∈ S, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) -
      (∑ s ∈ S ∩ T, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1)
  have hset : S \ T = S \ (S ∩ T) := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hgoal :
      (∑ s ∈ S \ T, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) =
        (∑ s ∈ S, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) -
          (∑ s ∈ S ∩ T, E.mass s * rt.acceptanceProduct B hpos D hDI K h l s.1) := by
    rw [hset]
    exact Finset.sum_sdiff_eq_sub (Finset.inter_subset_left)
  exact hgoal

noncomputable def liftedAcceptedMass {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (A : Finset (rt.ExtSample U Uset yI)) : ℝ :=
  ∑ l ∈ L, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn l (A ∩ rt.liftedFiber D hDI Uset yI l)

lemma liftedAcceptedMass_sdiff {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (L : Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U))
    (A C : Finset (rt.ExtSample U Uset yI)) :
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn L (A \ C) =
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn L A -
        rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn L (A ∩ C) := by
  classical
  let F : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) →
      Finset (rt.ExtSample U Uset yI) → ℝ :=
    fun l S => rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn l S
  change (∑ l ∈ L, F l ((A \ C) ∩ rt.liftedFiber D hDI Uset yI l)) =
    (∑ l ∈ L, F l (A ∩ rt.liftedFiber D hDI Uset yI l)) -
      (∑ l ∈ L, F l ((A ∩ C) ∩ rt.liftedFiber D hDI Uset yI l))
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have h1 : (A \ C) ∩ rt.liftedFiber D hDI Uset yI l =
      (A ∩ rt.liftedFiber D hDI Uset yI l) \
        (C ∩ rt.liftedFiber D hDI Uset yI l) := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 : (A ∩ C) ∩ rt.liftedFiber D hDI Uset yI l =
      (A ∩ rt.liftedFiber D hDI Uset yI l) ∩
        (C ∩ rt.liftedFiber D hDI Uset yI l) := by
    ext s
    simp only [Finset.mem_inter]
    tauto
  rw [h1, h2]
  exact rt.extendedAcceptedMass_sdiff (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn l _ _

lemma liftedFiber_subset_liftedPhaseGoodEvent {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (hl : l ∈ (rt.phaseEvent B hpos hE D hDI K h τ ∩
        rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)) :
    rt.liftedFiber D hDI Uset yI l ⊆
      rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε := by
  intro s hs
  have hcoord : rt.phaseCoords D hDI s.1 = l := (rt.mem_liftedFiber).mp hs
  obtain ⟨ω, hωG, hωl⟩ := Finset.mem_image.mp hl
  have hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
    (Finset.mem_inter.mp hωG).1
  have hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
    (Finset.mem_inter.mp hωG).2
  have hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI s.1 :=
    hωl.trans hcoord.symm
  have hs_phase : s.1 ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
    rt.phaseEvent_of_phaseCoords_eq B hpos hE D hDI K h τ hcoords hωphase
  have hs_good : s.1 ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
    (rt.goodEvent_iff_of_phaseCoords_eq B hpos hE D hDI K hU yI hyB h τ ε
      hcoords).mp hωgood
  exact (rt.mem_liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB
    h τ ε).mpr ⟨hs_phase, hs_good⟩

set_option maxHeartbeats 1000000 in
lemma liftedAcceptedMass_good_comparison_ge {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn
        ((rt.phaseEvent B hpos hE D hDI K h τ ∩
            rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI))
        (rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) := by
  classical
  let Lset := (rt.phaseEvent B hpos hE D hDI K h τ ∩
      rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)
  let A := rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
    rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  have hmain : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      ∑ l ∈ Lset, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn l
        (rt.liftedFiber D hDI Uset yI l ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε) := by
    simpa [Lset] using
      rt.extendedAcceptedMass_goodEvent_comparison_ge (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0 hε
  change ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
    ∑ l ∈ Lset, rt.extendedAcceptedMass B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn l (A ∩ rt.liftedFiber D hDI Uset yI l)
  refine le_trans hmain ?_
  apply Finset.sum_le_sum
  intro l hl
  have hsub := rt.liftedFiber_subset_liftedPhaseGoodEvent (D := D) (hDI := hDI)
    B hpos hE K hU yI hyB h τ ε hl
  have hset : A ∩ rt.liftedFiber D hDI Uset yI l =
      rt.liftedFiber D hDI Uset yI l ∩
        rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε := by
    ext s
    constructor
    · intro hs
      rw [Finset.mem_inter] at hs
      exact Finset.mem_inter.mpr ⟨hs.2, (Finset.mem_inter.mp hs.1).2⟩
    · intro hs
      rw [Finset.mem_inter] at hs
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hsub hs.1, hs.2⟩, hs.1⟩
  rw [hset]

set_option maxHeartbeats 1000000 in
lemma liftedAcceptedMass_acceptedEmbedding_ge {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (rdata0 : rt.ResampleData U Uset yI)
    {ε : ℝ} (hε : 0 < ε) :
    ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
        rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn
          ((rt.phaseEvent B hpos hE D hDI K h τ ∩
              rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI))
          (rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
            rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
            rt.nonEmbeddingEvent B Uset yI) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn
        ((rt.phaseEvent B hpos hE D hDI K h τ ∩
            rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI))
        (rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
          rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε ∩
          rt.embeddingEvent B Uset yI) := by
  classical
  let Lset := (rt.phaseEvent B hpos hE D hDI K h τ ∩
      rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image (rt.phaseCoords D hDI)
  let A := rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) B hpos hE K hU yI hyB h τ ε ∩
    rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε
  let N := rt.nonEmbeddingEvent B Uset yI
  let Emb := rt.embeddingEvent B Uset yI
  have hmain : ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) ≤
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn Lset A := by
    simpa [Lset, A] using
      rt.liftedAcceptedMass_good_comparison_ge (D := D) (hDI := hDI)
        B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn rdata0 hε
  have hdecomp := rt.liftedAcceptedMass_sdiff (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn Lset A N
  have hAemb : A ∩ Emb = A \ N := by
    ext s
    constructor
    · intro hs
      rw [Finset.mem_inter] at hs
      have hsEmb : rt.IsGlobalEmbedding B s.1 :=
        (rt.mem_embeddingEvent B).mp (by simpa [Emb] using hs.2)
      rw [Finset.mem_sdiff]
      refine ⟨hs.1, ?_⟩
      intro hsN
      have hsNotEmb : ¬ rt.IsGlobalEmbedding B s.1 :=
        (rt.mem_nonEmbeddingEvent B).mp (by simpa [N] using hsN)
      exact hsNotEmb hsEmb
    · intro hs
      rw [Finset.mem_sdiff] at hs
      rw [Finset.mem_inter]
      refine ⟨hs.1, ?_⟩
      apply (rt.mem_embeddingEvent B).mpr
      by_contra hnot
      have hsN : s ∈ N := by
        simpa [N] using (rt.mem_nonEmbeddingEvent B).mpr hnot
      exact hs.2 hsN
  change ε * ((c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D)))) -
      rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn Lset (A ∩ N) ≤
    rt.liftedAcceptedMass (D := D) (hDI := hDI) B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn Lset (A ∩ Emb)
  rw [hAemb, hdecomp]
  linarith

end LeafRootedTree

end LeafCondition
