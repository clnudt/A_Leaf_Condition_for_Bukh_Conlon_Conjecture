import LeafCondition.PhaseMarginal
import LeafCondition.EdgeLaw
import LeafCondition.TreeBranch
import LeafCondition.PhaseDefs
import Mathlib

/-!
# The interface law

We formalise the conditional law across an edge `uy` separating an old
component from the pending side.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable abbrev innerGraph (rt : LeafRootedTree V) : SimpleGraph ↥rt.I :=
  rt.G.induce (↑rt.I : Set V)

noncomputable def zOnB (Uset : Finset V) (y : V) (x : ↥rt.I → U) :
    ↥(rt.Bset Uset \ {y}) → U :=
  fun b => x ⟨b.1, rt.Bset_subset_I Uset (Finset.mem_sdiff.mp b.2).1⟩

lemma blockDist_inl_mass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (x : ↥rt.I → U) (f : ↥(rt.Rset Uset) → U) :
    (rt.blockDist B hpos D K x (Sum.inl ⟨Uset, hU⟩)).mass
        (rt.rootBlockFunEquiv (U := U) Uset f) =
      (K Uset (fun v : ↥Uset => x ⟨v.1, rt.component_subset_I hU v.2⟩)).mass f := by
  classical
  let e := rt.rootBlockFunEquiv (U := U) Uset
  change ((K Uset (fun v : ↥Uset =>
      x ⟨v.1, rt.component_subset_I hU v.2⟩)).map e.toFun).mass (e f) = _
  convert FinProb.map_equiv_mass
    (K Uset (fun v : ↥Uset => x ⟨v.1, rt.component_subset_I hU v.2⟩)) e (e f)
  exact (e.symm_apply_apply f).symm

lemma phaseLaw_prob_X_and_WU (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (S : Finset (↥rt.I → U)) (f : ↥(rt.Rset Uset) → U) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 ∈ S ∧
            (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
              rt.rootBlockFunEquiv (U := U) Uset f)) =
      ∑ x : ↥rt.I → U, if x ∈ S then
        (rt.innerLaw B hpos hE).mass x *
          (K Uset (fun v : ↥Uset =>
            x ⟨v.1, rt.component_subset_I hU v.2⟩)).mass f
      else 0 := by
  classical
  have h := rt.phaseLaw_prob_X_and_block B hpos hE D K S
    (Sum.inl ⟨Uset, hU⟩) (rt.rootBlockFunEquiv (U := U) Uset f)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · simp only [hx, if_true]
    rw [rt.blockDist_inl_mass B hpos D K hU x f]
  · simp [hx]

theorem interface_unnormalized
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I), ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (f : ↥(rt.Rset Uset) → U) (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a b : U) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 uI = a ∧ ω.1 yI = b ∧
            (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
              rt.rootBlockFunEquiv (U := U) Uset f ∧
            rt.zOnB Uset yI.1 ω.1 = z)) =
      (rt.innerPhaseLaw B hpos hE D K).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 uI = a ∧
            (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
              rt.rootBlockFunEquiv (U := U) Uset f ∧
            rt.zOnB Uset yI.1 ω.1 = z)) *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) := by
  classical
  let u1 : Split1Vertex uI A := splitV1 uI A
  let y1 : Split1Vertex uI A := ⟨yI, by simp [hyA]⟩
  let v2 : Split2Vertex A := splitV2 uI A huA
  let xU_of_x : (↥rt.I → U) → (↥Uset → U) := fun x v =>
    x ⟨v.1, rt.component_subset_I hU v.2⟩
  let xU_of_g2 : (Split2Vertex A → U) → (↥Uset → U) := fun g2 v =>
    g2 ⟨⟨v.1, rt.component_subset_I hU v.2⟩, by
      simpa using hUA v.1 v.2⟩
  let zOf_g2 : (Split2Vertex A → U) →
      (↥(rt.Bset Uset \ {yI.1}) → U) := fun g2 b =>
    g2 ⟨⟨b.1, rt.Bset_subset_I Uset (Finset.mem_sdiff.mp b.2).1⟩, by
      have hb : b.1 ∈ rt.Bset Uset := (Finset.mem_sdiff.mp b.2).1
      have hbne : b.1 ≠ yI.1 := by
        intro h
        exact (Finset.mem_sdiff.mp b.2).2 (Finset.mem_singleton.mpr h)
      simpa using hBA b.1 hb hbne⟩
  let w : (Split2Vertex A → U) → ℝ := fun g2 =>
    (K Uset (xU_of_g2 g2)).mass f *
      (if zOf_g2 g2 = z then 1 else 0)
  let S1L : Finset (Split1Vertex uI A → U) :=
    Finset.univ.filter (fun g1 => g1 y1 = b)
  let S1R : Finset (Split1Vertex uI A → U) := Finset.univ
  let S_L : Finset (↥rt.I → U) := Finset.univ.filter (fun x =>
    x uI = a ∧ x yI = b ∧ rt.zOnB Uset yI.1 x = z)
  let S_R : Finset (↥rt.I → U) := Finset.univ.filter (fun x =>
    x uI = a ∧ rt.zOnB Uset yI.1 x = z)
  have hPL_filter : (Finset.univ.filter (fun ω : rt.Sample U =>
        ω.1 uI = a ∧ ω.1 yI = b ∧
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
            rt.rootBlockFunEquiv (U := U) Uset f ∧
          rt.zOnB Uset yI.1 ω.1 = z)) =
      Finset.univ.filter (fun ω : rt.Sample U =>
        ω.1 ∈ S_L ∧
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
            rt.rootBlockFunEquiv (U := U) Uset f) := by
    ext ω
    simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hPR_filter : (Finset.univ.filter (fun ω : rt.Sample U =>
        ω.1 uI = a ∧
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
            rt.rootBlockFunEquiv (U := U) Uset f ∧
          rt.zOnB Uset yI.1 ω.1 = z)) =
      Finset.univ.filter (fun ω : rt.Sample U =>
        ω.1 ∈ S_R ∧
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
            rt.rootBlockFunEquiv (U := U) Uset f) := by
    ext ω
    simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hPL := rt.phaseLaw_prob_X_and_WU B hpos hE D K hU S_L f
  have hPR := rt.phaseLaw_prob_X_and_WU B hpos hE D K hU S_R f
  rw [hPL_filter, hPR_filter, hPL, hPR]
  let μ1 : FinProb (Split1Vertex uI A → U) :=
    treeHomLaw ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))) hH1
      (fun x : Split1Vertex uI A => rt.colour x.1)
      (by intro x y hxy; exact rt.colour_proper hxy) B hpos hE
  let μ2 : FinProb (Split2Vertex A → U) :=
    treeHomLaw ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)) hH2
      (fun x : Split2Vertex A => rt.colour x.1)
      (by intro x y hxy; exact rt.colour_proper hxy) B hpos hE
  let q : ℝ := if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0
  let sum1L : ℝ := ∑ g1 : Split1Vertex uI A → U,
    if g1 u1 = a ∧ g1 y1 = b then μ1.mass g1 else 0
  let sum1R : ℝ := ∑ g1 : Split1Vertex uI A → U,
    if g1 u1 = a then μ1.mass g1 else 0
  let S2 : ℝ := ∑ g2 : Split2Vertex A → U,
    if g2 v2 = a then μ2.mass g2 * w g2 else 0
  have hptL : ∀ x : ↥rt.I → U,
      (if x ∈ S_L then
          (rt.innerLaw B hpos hE).mass x *
            (K Uset (xU_of_x x)).mass f
        else 0) =
      (if x uI = a ∧ (fun z : Split1Vertex uI A => x z.1) ∈ S1L then
          (rt.innerLaw B hpos hE).mass x *
            w (fun z : Split2Vertex A => x z.1)
        else 0) := by
    intro x
    have hxU : xU_of_g2 (fun z : Split2Vertex A => x z.1) = xU_of_x x := rfl
    have hz : zOf_g2 (fun z : Split2Vertex A => x z.1) =
        rt.zOnB Uset yI.1 x := rfl
    by_cases hx : x ∈ S_L
    · have hxs := hx
      simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
      obtain ⟨hxu, hxy, hxz⟩ := hxs
      have hcond : x uI = a ∧
          (fun z : Split1Vertex uI A => x z.1) ∈ S1L := by
        refine ⟨hxu, ?_⟩
        simp only [S1L, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [y1] using hxy
      rw [if_pos hx, if_pos hcond]
      dsimp only [w]
      rw [hxU, hz, if_pos hxz]
      simp
    · by_cases hcond : x uI = a ∧
          (fun z : Split1Vertex uI A => x z.1) ∈ S1L
      · have hxy : x yI = b := by
          have hmem := hcond.2
          simp only [S1L, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          simpa [y1] using hmem
        have hne : zOf_g2 (fun z : Split2Vertex A => x z.1) ≠ z := by
          intro hz'
          apply hx
          simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hcond.1, hxy, ?_⟩
          rw [← hz]
          exact hz'
        rw [if_neg hx, if_pos hcond]
        dsimp only [w]
        rw [if_neg hne]
        simp
      · rw [if_neg hx, if_neg hcond]
  have hptR : ∀ x : ↥rt.I → U,
      (if x ∈ S_R then
          (rt.innerLaw B hpos hE).mass x *
            (K Uset (xU_of_x x)).mass f
        else 0) =
      (if x uI = a ∧ (fun z : Split1Vertex uI A => x z.1) ∈ S1R then
          (rt.innerLaw B hpos hE).mass x *
            w (fun z : Split2Vertex A => x z.1)
        else 0) := by
    intro x
    have hxU : xU_of_g2 (fun z : Split2Vertex A => x z.1) = xU_of_x x := rfl
    have hz : zOf_g2 (fun z : Split2Vertex A => x z.1) =
        rt.zOnB Uset yI.1 x := rfl
    by_cases hx : x ∈ S_R
    · have hxs := hx
      simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
      obtain ⟨hxu, hxz⟩ := hxs
      have hcond : x uI = a ∧
          (fun z : Split1Vertex uI A => x z.1) ∈ S1R := by
        refine ⟨hxu, by simp [S1R]⟩
      rw [if_pos hx, if_pos hcond]
      dsimp only [w]
      rw [hxU, hz, if_pos hxz]
      simp
    · by_cases hu : x uI = a
      · have hcond : x uI = a ∧
            (fun z : Split1Vertex uI A => x z.1) ∈ S1R :=
          ⟨hu, by simp [S1R]⟩
        have hne : zOf_g2 (fun z : Split2Vertex A => x z.1) ≠ z := by
          intro hz'
          apply hx
          simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hu, ?_⟩
          rw [← hz]
          exact hz'
        rw [if_neg hx, if_pos hcond]
        dsimp only [w]
        rw [if_neg hne]
        simp
      · have hcond : ¬ (x uI = a ∧
            (fun z : Split1Vertex uI A => x z.1) ∈ S1R) := by
          intro h; exact hu h.1
        rw [if_neg hx, if_neg hcond]
  have hPsumL : (∑ x : ↥rt.I → U,
        if x ∈ S_L then
          (rt.innerLaw B hpos hE).mass x *
            (K Uset (xU_of_x x)).mass f
        else 0) =
      ∑ x : ↥rt.I → U,
        if x uI = a ∧ (fun z : Split1Vertex uI A => x z.1) ∈ S1L then
          (rt.innerLaw B hpos hE).mass x *
            w (fun z : Split2Vertex A => x z.1)
        else 0 :=
    Finset.sum_congr rfl fun x _ => hptL x
  have hPsumR : (∑ x : ↥rt.I → U,
        if x ∈ S_R then
          (rt.innerLaw B hpos hE).mass x *
            (K Uset (xU_of_x x)).mass f
        else 0) =
      ∑ x : ↥rt.I → U,
        if x uI = a ∧ (fun z : Split1Vertex uI A => x z.1) ∈ S1R then
          (rt.innerLaw B hpos hE).mass x *
            w (fun z : Split2Vertex A => x z.1)
        else 0 :=
    Finset.sum_congr rfl fun x _ => hptR x
  change (∑ x : ↥rt.I → U,
        if x ∈ S_L then
          (rt.innerLaw B hpos hE).mass x *
            (K Uset (xU_of_x x)).mass f
        else 0) =
      (∑ x : ↥rt.I → U,
        if x ∈ S_R then
          (rt.innerLaw B hpos hE).mass x *
            (K Uset (xU_of_x x)).mass f
        else 0) * q
  rw [hPsumL, hPsumR]
  have hW_L := treeHomLaw_split_weighted_sum (innerGraph rt) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro x y hxy; exact rt.colour_proper hxy)
    B hpos hE uI A huA hH1 hH2 hnoCross a S1L w
  have hW_R := treeHomLaw_split_weighted_sum (innerGraph rt) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro x y hxy; exact rt.colour_proper hxy)
    B hpos hE uI A huA hH1 hH2 hnoCross a S1R w
  have hinner : (rt.innerLaw B hpos hE) =
      treeHomLaw (innerGraph rt) rt.isTree_induce_I
        (fun x : ↥rt.I => rt.colour x.1)
        (by intro x y hxy; exact rt.colour_proper hxy) B hpos hE := rfl
  have hW_L' : (∑ x : ↥rt.I → U,
        if x uI = a ∧ (fun z : Split1Vertex uI A => x z.1) ∈ S1L then
          (rt.innerLaw B hpos hE).mass x *
            w (fun z : Split2Vertex A => x z.1)
        else 0) =
      ((ecard B.G : ℝ) / (deg B.G a : ℝ)) * sum1L * S2 := by
    rw [hinner]
    dsimp only [sum1L, S2, μ1, μ2]
    simpa [S1L, u1, y1, v2] using hW_L
  have hW_R' : (∑ x : ↥rt.I → U,
        if x uI = a ∧ (fun z : Split1Vertex uI A => x z.1) ∈ S1R then
          (rt.innerLaw B hpos hE).mass x *
            w (fun z : Split2Vertex A => x z.1)
        else 0) =
      ((ecard B.G : ℝ) / (deg B.G a : ℝ)) * sum1R * S2 := by
    rw [hinner]
    dsimp only [sum1R, S2, μ1, μ2]
    simpa [S1R, u1, y1, v2] using hW_R
  have hEdge : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).Adj u1 y1 := by
    dsimp only [innerGraph, u1, y1, splitV1]
    exact huy
  have hEdgeLaw := treeHomLaw_edge_cond
    ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))) hH1
    (fun x : Split1Vertex uI A => rt.colour x.1)
    (by intro x y hxy; exact rt.colour_proper hxy) B hpos hE hEdge a b
  have hsum1L : sum1L =
      μ1.prob (Finset.univ.filter (fun g1 : Split1Vertex uI A → U =>
        g1 u1 = a ∧ g1 y1 = b)) := by
    dsimp [sum1L]
    rw [FinProb.prob, Finset.sum_filter]
  have hsum1R : sum1R =
      μ1.prob (Finset.univ.filter (fun g1 : Split1Vertex uI A → U =>
        g1 u1 = a)) := by
    dsimp [sum1R]
    rw [FinProb.prob, Finset.sum_filter]
  have hsum1_cond : sum1L = sum1R * q := by
    rw [hsum1L, hsum1R]
    simpa [μ1, q] using hEdgeLaw
  rw [hW_L', hW_R', hsum1_cond]
  ring

end LeafRootedTree

end LeafCondition
