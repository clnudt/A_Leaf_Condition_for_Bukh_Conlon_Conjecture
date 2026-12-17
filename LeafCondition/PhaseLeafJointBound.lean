import LeafCondition.PhaseJointPrediction
import LeafCondition.PhaseGeometry
import LeafCondition.PhaseOutside
import LeafCondition.OneBoundary
import LeafCondition.BranchGeometry
import LeafCondition.QuotientTree
import LeafCondition.SmallTree
import LeafCondition.OneBoundarySequence
import LeafCondition.PhaseTerminalContradiction
import LeafCondition.PhaseAcceptedOldBound
import LeafCondition.PhaseInitialSuccessor

/-! # Leaf old-component interface geometry and the joint prediction bound

The component-choice lemma produces an old component `C` of `T[D]` with a
single boundary vertex.  This file turns that condition into the exact
interface geometry used by `jointPredictionMass_le_jointConstant`.
-/

namespace LeafCondition

open Finset
open Filter
open scoped BigOperators

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]
variable {U : Type u} [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma imageInI_image {C : Finset V} (hCI : C ⊆ rt.I) :
    (rt.imageInI C).image Subtype.val = C := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, hav⟩
    rw [← hav]
    exact rt.mem_imageInI.mp ha
  · intro hv
    exact Finset.mem_image.mpr
      ⟨⟨v, hCI hv⟩, rt.mem_imageInI.mpr hv, rfl⟩

set_option maxHeartbeats 4000000 in
lemma leaf_component_geometry
    {D Uset C : Finset V} (hDI : D ⊆ rt.I) (hU : Uset ∈ rt.components D)
    (hC : C ∈ rt.components (rt.I \ D))
    (hBcard : (rt.Bset C).card = 1)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1) (hyC : yI.1 ∈ C)
    (r1 r2 : ↥(rt.Rset D))
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI) :
    let A := rt.imageInI C
    let A1 := A \ {yI}
    (A.image Subtype.val = C) ∧ (C ⊆ D) ∧ (C ⊆ rt.I) ∧
      (yI ∈ A) ∧ (uI ∉ A) ∧
      (A.image Subtype.val ∈ rt.components (rt.I \ D)) ∧
      (∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
        (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A) ∧
      ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree ∧
      ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) ∧
      (∀ z (hz : z ∈ Uset),
        (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A) ∧
      (insert yI A1 = A) ∧ (yI ∉ A1) ∧
      ((innerGraph rt).induce (insert yI A1 : Set ↥rt.I)).IsTree ∧
      ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree ∧
      (∀ a ∈ A1, ∀ b ∈ Finset.univ \ (insert yI A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) ∧
      rt.cBlockPred D C (Sum.inr r1) ∧ rt.cBlockPred D C (Sum.inr r2) := by
  classical
  let A : Finset ↥rt.I := rt.imageInI C
  let A1 : Finset ↥rt.I := rt.imageInI C \ {yI}
  have hCD : C ⊆ D := by
    have h := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  have hCI : C ⊆ rt.I := hCD.trans hDI
  have hAimg : A.image Subtype.val = C := rt.imageInI_image hCI
  have hCconnG : (rt.G.induce (C : Set V)).Connected := rt.component_connected hC
  have hAconn : ((innerGraph rt).induce (A : Set ↥rt.I)).Connected :=
    rt.connected_imageInI hCI hCconnG
  have huU_ID : uI.1 ∈ rt.I \ D := rt.component_subset_I_sdiff hU huU
  have huI_notC : uI.1 ∉ C := fun h => (Finset.mem_sdiff.mp huU_ID).2 (hCD h)
  have hyA : yI ∈ A := rt.mem_imageInI.mpr hyC
  have huA : uI ∉ A := by
    intro h
    exact huI_notC (rt.mem_imageInI.mp h)
  have huyH : (innerGraph rt).Adj uI yI := by simpa [innerGraph] using huy
  have huI_mem_BsetC : uI.1 ∈ rt.Bset C :=
    rt.mem_Bset.mpr ⟨uI.2, huI_notC, yI.1, hyC, huy.symm⟩
  have hBsetC : rt.Bset C = {uI.1} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBcard
    have hb' : b = uI.1 := by
      have hmem : uI.1 ∈ ({b} : Finset V) := by rw [← hb]; exact huI_mem_BsetC
      have hmem_eq : uI.1 = b := by simpa using hmem
      exact hmem_eq.symm
    rw [hb, hb']
  have hH1conn : ((innerGraph rt).induce
      (insert uI (A : Set ↥rt.I))).Connected :=
    connected_induce_insert (H := innerGraph rt) (A := A) (v := uI) (y := yI)
      hAconn huA hyA huyH
  have hH1std : ((innerGraph rt).induce
      (insert uI (A : Set ↥rt.I))).IsTree :=
    ⟨hH1conn, rt.isTree_induce_I.isAcyclic.induce _⟩
  have hH2connG : (rt.G.induce ((rt.I \ C : Finset V) : Set V)).Connected :=
    rt.connected_induce_sdiff_of_Bset_card_one hBcard
  have hH2conn : ((innerGraph rt).induce
      (↑(rt.imageInI (rt.I \ C)) : Set ↥rt.I)).Connected :=
    rt.connected_imageInI (by intro x hx; exact (Finset.mem_sdiff.mp hx).1) hH2connG
  have himage_compl : rt.imageInI (rt.I \ C) = Finset.univ \ A := by
    ext z
    simp only [rt.mem_imageInI, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hzC⟩ hzA
      exact hzC (rt.mem_imageInI.mp hzA)
    · intro hzA
      exact ⟨z.2, fun hzC => hzA (rt.mem_imageInI.mpr hzC)⟩
  rw [himage_compl] at hH2conn
  have hH2std : ((innerGraph rt).induce
      (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree :=
    ⟨hH2conn, rt.isTree_induce_I.isAcyclic.induce _⟩
  have hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b := by
    intro a haA b hb hab
    have hbnotA : b ∉ A := by
      have h := (Finset.mem_sdiff.mp hb).2
      intro hbA
      exact h (by simp [hbA])
    have hbnotC : b.1 ∉ C := fun hbC => hbnotA (rt.mem_imageInI.mpr hbC)
    have haC : a.1 ∈ C := rt.mem_imageInI.mp haA
    have hGB : rt.G.Adj a.1 b.1 := by simpa [innerGraph] using hab
    have hbBsetC : b.1 ∈ rt.Bset C :=
      rt.mem_Bset.mpr ⟨b.2, hbnotC, a.1, haC, hGB⟩
    have hbI : b.1 = uI.1 := by
      have hmem : b.1 ∈ ({uI.1} : Finset V) := by rwa [← hBsetC]
      simpa using hmem
    have hb_eq : b = uI := Subtype.ext hbI
    have hbnotinsert : b ∉ insert uI A := (Finset.mem_sdiff.mp hb).2
    exact hbnotinsert (by simp [hb_eq])
  have hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A := by
    intro z hz hzy hzA
    have hzC : z ∈ C := rt.mem_imageInI.mp hzA
    have hzI : z ∈ rt.I := rt.Bset_subset_I Uset hz
    obtain ⟨hzI', hzNotU, a, haU, hadj⟩ := rt.mem_Bset.mp hz
    have haU_ID : a ∈ rt.I \ D := rt.component_subset_I_sdiff hU haU
    have ha_notC : a ∉ C := fun haC => (Finset.mem_sdiff.mp haU_ID).2 (hCD haC)
    have haI : a ∈ rt.I := (Finset.mem_sdiff.mp haU_ID).1
    have haBsetC : a ∈ rt.Bset C :=
      rt.mem_Bset.mpr ⟨haI, ha_notC, z, hzC, hadj.symm⟩
    have ha_eq : a = uI.1 := by
      have hmem : a ∈ ({uI.1} : Finset V) := by rwa [← hBsetC]
      simpa using hmem
    have hzH : (innerGraph rt).Adj uI ⟨z, hzI⟩ := by
      have h := hadj
      rw [ha_eq] at h
      simpa [innerGraph] using h
    have hzy' := IsTree.atMostOneAdjacentOfConnected rt.isTree_induce_I
      hAconn huA ⟨z, hzI⟩ hzA yI hyA hzH huyH
    exact hzy (congrArg Subtype.val hzy')
  have hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A := by
    intro z hz hzA
    have hzC : z ∈ C := rt.mem_imageInI.mp hzA
    have hzID : z ∈ rt.I \ D := rt.component_subset_I_sdiff hU hz
    exact (Finset.mem_sdiff.mp hzID).2 (hCD hzC)
  have hA1 : insert yI A1 = A := by
    change insert yI (A \ {yI}) = A
    ext z
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hz, -⟩)
      · exact hyA
      · exact hz
    · intro hz
      by_cases hzy : z = yI
      · exact Or.inl hzy
      · exact Or.inr ⟨hz, hzy⟩
  have hyA1 : yI ∉ A1 := by
    simp [A1]
  have hsplit := rt.interface_tree_split_at_y uI yI (rt.imageInI C) huA hyA huyH
    hAconn hH2std hnoCross
  have hcoeeq : ((A1 : Finset ↥rt.I) : Set ↥rt.I) =
      ((A : Finset ↥rt.I) : Set ↥rt.I) \ ({yI} : Set ↥rt.I) := by
    ext z
    simp [A1, A, Finset.mem_sdiff, Finset.mem_singleton]
  have hpred1 : rt.cBlockPred D C (Sum.inr r1) := by
    change (rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩).1 ∈ C
    rw [hr1]
    exact hyC
  have hpred2 : rt.cBlockPred D C (Sum.inr r2) := by
    change (rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩).1 ∈ C
    rw [hr2]
    exact hyC
  have hsplit1 : ((innerGraph rt).induce (insert yI A1 : Set ↥rt.I)).IsTree := by
    have h := hsplit.1
    rw [← hcoeeq] at h
    exact h
  have hsplit2 : ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree := by
    simpa [A1, A] using hsplit.2.1
  have hsplit3 : (∀ a ∈ A1,
      ∀ b ∈ Finset.univ \ (insert yI A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) := by
    simpa [A1, A] using hsplit.2.2
  refine ⟨hAimg, hCD, hCI, hyA, huA, ?_, hBA, hH1std, hH2std, hnoCross, hUA,
    hA1, hyA1, hsplit1, hsplit2, hsplit3, hpred1, hpred2⟩
  rw [hAimg]
  exact hC

lemma eS_eq_card_add_otherCBlockIndex
    {D C : Finset V} (hDI : D ⊆ rt.I) (hC : C ∈ rt.components (rt.I \ D))
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D C (Sum.inr r1))
    (hr2 : rt.cBlockPred D C (Sum.inr r2)) :
    rt.eS C = (C.card : ℝ) +
      (Fintype.card (rt.OtherCBlockIndex D C r1 r2) : ℝ) + 1 := by
  classical
  have hCD : C ⊆ D := by
    have h := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  have hCI : C ⊆ rt.I := hCD.trans hDI
  have hCconnG : (rt.G.induce (C : Set V)).Connected := rt.component_connected hC
  have htree : (rt.G.induce (C : Set V)).IsTree :=
    ⟨hCconnG, rt.isTree.isAcyclic.induce _⟩
  have hcardE := tree_ecard_add_one (rt.G.induce (C : Set V)) htree
  have hcardE' : (C.card : ℝ) = (ecard (rt.G.induce (C : Set V)) : ℝ) + 1 := by
    have hcard : Fintype.card ↥C = C.card := Fintype.card_coe C
    have h := congrArg (fun k : ℕ => (k : ℝ)) hcardE
    push_cast at h
    rw [hcard] at h
    linarith
  have hsum_cast : (∑ v ∈ C, (rt.dR v : ℝ)) = ((rt.Rset C).card : ℝ) := by
    rw [rt.card_Rset_eq_sum_dR C]
    push_cast
    rfl
  have heS' : rt.eS C = (C.card : ℝ) + ((rt.Rset C).card : ℝ) - 1 := by
    rw [rt.eS_eq C hCI, edgesIn_eq_ecard_induce, hsum_cast]
    have hcard_ecard : (ecard (rt.G.induce (C : Set V)) : ℝ) = (C.card : ℝ) - 1 := by
      linarith
    rw [hcard_ecard]
    ring
  have hsum_ge2 : 2 ≤ (rt.Rset C).card := by
    have hr1R : r1.1 ∈ rt.Rset C := by
      rw [rt.mem_Rset]
      refine ⟨rt.Rset_subset_R D r1.2, ?_⟩
      have hp : (rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩).1 ∈ C := by
        simpa [cBlockPred] using hr1
      exact ⟨(rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩).1, hp,
        (rt.rootParent_adj (r := ⟨r1.1, rt.Rset_subset_R D r1.2⟩)).symm⟩
    have hr2R : r2.1 ∈ rt.Rset C := by
      rw [rt.mem_Rset]
      refine ⟨rt.Rset_subset_R D r2.2, ?_⟩
      have hp : (rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩).1 ∈ C := by
        simpa [cBlockPred] using hr2
      exact ⟨(rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩).1, hp,
        (rt.rootParent_adj (r := ⟨r2.1, rt.Rset_subset_R D r2.2⟩)).symm⟩
    have hne : r1.1 ≠ r2.1 := by
      intro h
      exact h12 (Subtype.ext h)
    have hpair : ({r1.1, r2.1} : Finset V) ⊆ rt.Rset C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr1R
      · exact hr2R
    have hcard2 : ({r1.1, r2.1} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem]
      · simp
      · simpa using hne
    have := Finset.card_le_card hpair
    omega
  have hNcard := rt.card_otherCBlockIndex D C hCD r1 r2 hr1 hr2 h12
  have hRcard := rt.card_Rset_eq_sum_dR C
  have hsum_ge2' : 2 ≤ ∑ v ∈ C, rt.dR v := by
    rw [← hRcard]
    exact hsum_ge2
  have hRcardN : (rt.Rset C).card =
      Fintype.card (rt.OtherCBlockIndex D C r1 r2) + 2 := by
    omega
  rw [heS', hRcardN]
  push_cast
  ring

set_option maxHeartbeats 8000000 in
lemma jointConstant_le_M_pow
    (B : BipartiteHost U) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I)
    (hC : A.image Subtype.val ∈ rt.components (rt.I \ D))
    (hCD : A.image Subtype.val ⊆ D)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (κ lam : ℝ) (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hadm : rt.IsAdmissible lam) :
    rt.jointConstant B D A r1 r2 κ τ ε ≤
      (2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) *
          (κ ^ 3 / (2 * τ ^ 2 * ε)) *
          (κ ^ (Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2)))) /
        ((B.n : ℝ) * (B.p ^ lam)) ^
          (Fintype.card ↥(A.image Subtype.val) : ℝ) := by
  classical
  let c : ℕ := Fintype.card ↥(A.image Subtype.val)
  let a : ℕ := Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2)
  have hcardCnat : (A.image Subtype.val).card = c := by
    dsimp [c]
    rw [Fintype.card_coe]
  have hcardCr : ((A.image Subtype.val).card : ℝ) = (c : ℝ) := by
    exact_mod_cast hcardCnat
  have hCnonempty : (A.image Subtype.val).Nonempty := rt.component_nonempty hC
  have hcposN : 0 < c := by
    rw [← hcardCnat]
    exact Finset.card_pos.mpr hCnonempty
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcposN
  have hCI : A.image Subtype.val ⊆ rt.I :=
    (rt.component_subset_I_sdiff hC).trans Finset.sdiff_subset
  have hκpos : 0 < κ := hNr.1
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hppos : 0 < B.p := B.p_pos hNr hn hE
  have hp_le_one : B.p ≤ 1 := B.p_le_one hn
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hd_eq : B.avgDegree = (B.n : ℝ) * B.p := B.avgDegree_eq_n_mul_p hn
  have hconst_pos : 0 < 2 * (κ : ℝ) ^ (c : ℝ) *
      (κ ^ 3 / (2 * τ ^ 2 * ε)) * (κ ^ (a : ℕ)) := by
    have h1 : 0 < (κ : ℝ) ^ (c : ℝ) := Real.rpow_pos_of_pos hκpos _
    have h2 : 0 < κ ^ 3 / (2 * τ ^ 2 * ε) :=
      div_pos (pow_pos hκpos 3) (by positivity)
    have h3 : 0 < κ ^ a := pow_pos hκpos _
    exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3
  have hK_eq : rt.jointConstant B D A r1 r2 κ τ ε =
      (2 * (κ : ℝ) ^ (c : ℝ) * (κ ^ 3 / (2 * τ ^ 2 * ε)) * (κ ^ a)) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((c : ℝ) - 1) *
          (B.p : ℝ) ^ a * (B.p : ℝ) ^ 2) := by
    unfold jointConstant
    change (2 * (κ : ℝ) ^ (c : ℝ) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((c : ℝ) - 1))) *
        ((κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2) *
        (κ / B.p) ^ a =
      (2 * (κ : ℝ) ^ (c : ℝ) * (κ ^ 3 / (2 * τ ^ 2 * ε)) * (κ ^ a)) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((c : ℝ) - 1) *
          (B.p : ℝ) ^ a * (B.p : ℝ) ^ 2)
    rw [div_pow, inv_pow]
    field_simp [hppos.ne', hdpos.ne', hnR.ne', (pow_pos hppos a).ne']
  have hn_split : (B.n : ℝ) * (B.n : ℝ) ^ ((c : ℝ) - 1) =
      (B.n : ℝ) ^ (c : ℝ) := by
    have hc1 : (c : ℝ) = ((c : ℝ) - 1) + 1 := by ring
    rw [hc1, Real.rpow_add hnR, Real.rpow_one]
    ring_nf
  have hden_eq : (B.n : ℝ) * (B.avgDegree : ℝ) ^ ((c : ℝ) - 1) *
        (B.p : ℝ) ^ a * (B.p : ℝ) ^ 2 =
      (B.n : ℝ) ^ (c : ℝ) * (B.p : ℝ) ^ ((c : ℝ) + (a : ℝ) + 1) := by
    rw [hd_eq, Real.mul_rpow hnR.le hppos.le]
    rw [show (B.n : ℝ) * ((B.n : ℝ) ^ ((c : ℝ) - 1) *
          (B.p : ℝ) ^ ((c : ℝ) - 1)) * (B.p : ℝ) ^ a * (B.p : ℝ) ^ 2 =
        ((B.n : ℝ) * (B.n : ℝ) ^ ((c : ℝ) - 1)) *
          ((B.p : ℝ) ^ ((c : ℝ) - 1) * ((B.p : ℝ) ^ a * (B.p : ℝ) ^ 2)) by ring]
    rw [show (B.p : ℝ) ^ a * (B.p : ℝ) ^ 2 = (B.p : ℝ) ^ (a + 2) by
      rw [pow_add]]
    rw [hn_split, ← Real.rpow_natCast (B.p : ℝ) (a + 2),
      ← Real.rpow_add hppos]
    rw [show ((c : ℝ) - 1 + ((a + 2 : ℕ) : ℝ)) = (c : ℝ) + (a : ℝ) + 1 by
      push_cast
      ring]
  have heS : rt.eS (A.image Subtype.val) = (c : ℝ) + (a : ℝ) + 1 := by
    have h := rt.eS_eq_card_add_otherCBlockIndex hDI hC r1 r2 h12 hr1 hr2
    rw [h, hcardCr]
  have he_le : (c : ℝ) + (a : ℝ) + 1 ≤ lam * (c : ℝ) := by
    have h := hadm.2.2 (A.image Subtype.val) hCI hCnonempty
      (rt.component_connected hC)
    rw [heS, hcardCr] at h
    linarith
  have hp_pow_ge : (B.p : ℝ) ^ (lam * (c : ℝ)) ≤
      (B.p : ℝ) ^ ((c : ℝ) + (a : ℝ) + 1) :=
    Real.rpow_le_rpow_of_exponent_ge hppos hp_le_one he_le
  have hM_eq : ((B.n : ℝ) * (B.p ^ lam)) ^ (c : ℝ) =
      (B.n : ℝ) ^ (c : ℝ) * (B.p : ℝ) ^ (lam * (c : ℝ)) := by
    rw [Real.mul_rpow hnR.le (Real.rpow_nonneg hppos.le _)]
    congr 1
    exact (Real.rpow_mul hppos.le lam (c : ℝ)).symm
  have hden_ge : ((B.n : ℝ) * (B.p ^ lam)) ^ (c : ℝ) ≤
      (B.n : ℝ) ^ (c : ℝ) * (B.p : ℝ) ^ ((c : ℝ) + (a : ℝ) + 1) := by
    rw [hM_eq]
    exact mul_le_mul_of_nonneg_left hp_pow_ge (Real.rpow_nonneg hnR.le _)
  have hMpos : 0 < ((B.n : ℝ) * (B.p ^ lam)) ^ (c : ℝ) := by
    apply Real.rpow_pos_of_pos
    exact mul_pos hnR (Real.rpow_pos_of_pos hppos _)
  rw [hK_eq, hden_eq]
  exact div_le_div_of_nonneg_left hconst_pos.le hMpos hden_ge

set_option maxHeartbeats 4000000 in
lemma jointConstant_tendsto_zero
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I)
    (hC : A.image Subtype.val ∈ rt.components (rt.I \ D))
    (hCD : A.image Subtype.val ⊆ D)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (hr1 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1))
    (hr2 : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2))
    (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε)
    (hκ1 : 1 ≤ κ) (hadm : rt.IsAdmissible lam) :
    Filter.Tendsto
      (fun n : ℕ => rt.jointConstant (S.B n) D A r1 r2 κ τ ε)
      Filter.atTop (nhds 0) := by
  classical
  let c : ℕ := Fintype.card ↥(A.image Subtype.val)
  let const : ℝ := 2 * (κ : ℝ) ^ (Fintype.card ↥(A.image Subtype.val) : ℝ) *
    (κ ^ 3 / (2 * τ ^ 2 * ε)) *
    (κ ^ (Fintype.card (rt.OtherCBlockIndex D (A.image Subtype.val) r1 r2)))
  let mseq : ℕ → ℝ := fun n => ((S.B n).n : ℝ) * ((S.B n).p ^ lam)
  have hcposN : 0 < c := by
    dsimp [c]
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr (rt.component_nonempty hC)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcposN
  have hbase : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hm : Filter.Tendsto mseq Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun n => S.p_lam n) hbase
  have hpow : Filter.Tendsto (fun n : ℕ => (mseq n) ^ (c : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hcpos).comp hm
  have hconst_div : Filter.Tendsto
      (fun n : ℕ => const / (mseq n) ^ (c : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hbound : ∀ n : ℕ,
      rt.jointConstant (S.B n) D A r1 r2 κ τ ε ≤
        const / (mseq n) ^ (c : ℝ) := by
    intro n
    have h := rt.jointConstant_le_M_pow (B := S.B n) (hE := S.hEAt n) D hDI A
      hC hCD r1 r2 h12 hr1 hr2 κ lam (S.nearRegular n) (S.hnAt n) hκ1
      τ ε hτ hε hadm
    exact h
  have hnonneg : ∀ n : ℕ,
      0 ≤ rt.jointConstant (S.B n) D A r1 r2 κ τ ε := by
    intro n
    exact rt.jointConstant_nonneg (B := S.B n) (hpos := S.hposAt n)
      (hE := S.hEAt n) D A r1 r2 κ τ ε hτ hε (S.nearRegular n)
      (S.hnAt n) hκ1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst_div
    hnonneg hbound

set_option maxHeartbeats 16000000 in
theorem hJointC_of_leaf_component
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hκ1 : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (ε : ℝ) (hε : 0 < ε)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (C : Finset V) (hC : C ∈ rt.components (rt.I \ D))
    (hBcard : (rt.Bset C).card = 1) (hyC : yI.1 ∈ C) :
    ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ g : (↥rt.R → S.W n) → (↥C → S.W n),
        rt.jointPredictionMass (B := S.B n) (hpos := S.hposAt n)
          (hE := S.hEAt n) (D := D) (hDI := hDI) (K := Kfun n)
          (h := h n) (δ := δ n) (τ := τ) (c0 := c0) (hphase := hphase n)
          (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB)
          (r1 := r1) (r2 := r2) (hn := S.hnAt n) (ε := ε) (C := C)
          (hCI := (rt.component_subset_I_sdiff hC).trans Finset.sdiff_subset) g ≤ ε' := by
  classical
  have hCD : C ⊆ D := by
    have h := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  have hCI : C ⊆ rt.I := hCD.trans hDI
  obtain ⟨hAimg, hCD', hCI', hyA, huA, hCcomp, hBA, hH1std, hH2std,
    hnoCross, hUA, hA1, hyA1, hH1, hH2, hnoCross1, hpred1, hpred2⟩ :=
    rt.leaf_component_geometry hDI hU hC hBcard uI yI huU hyB huy hyC r1 r2 hr1 hr2
  let A : Finset ↥rt.I := rt.imageInI C
  let A1 : Finset ↥rt.I := A \ {yI}
  have hAD_A : A.image Subtype.val ⊆ D := by
    rw [hAimg]
    exact hCD
  have hCI_A : A.image Subtype.val ⊆ rt.I := by
    rw [hAimg]
    exact hCI
  have hpred1A : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r1) := by
    rwa [hAimg]
  have hpred2A : rt.cBlockPred D (A.image Subtype.val) (Sum.inr r2) := by
    rwa [hAimg]
  have hτ : 0 < τ := (hphase 0).1
  have hktendsto : Filter.Tendsto
      (fun n : ℕ => rt.jointConstant (S.B n) D A r1 r2 κ τ ε)
      Filter.atTop (nhds 0) :=
    rt.jointConstant_tendsto_zero S D hDI A hCcomp hAD_A r1 r2 h12 hpred1A hpred2A
      τ ε hτ hε hκ1 hadm
  intro ε' hε'
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      rt.jointConstant (S.B n) D A r1 r2 κ τ ε < ε' :=
    (tendsto_order.1 hktendsto).2 ε' hε'
  filter_upwards [hev] with n hn
  intro g
  let g' : (↥rt.R → S.W n) → (↥(A.image Subtype.val) → S.W n) :=
    fun w c => g w ⟨c.1, by rw [← hAimg]; exact c.2⟩
  have hEv : LeafCondition.xAssignEvent rt C hCI g =
      LeafCondition.xAssignEvent rt (A.image Subtype.val) hCI_A g' := by
    ext ω
    simp only [LeafCondition.xAssignEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      funext d
      have hdC : d.1 ∈ C := by rw [← hAimg]; exact d.2
      have hval := congrFun h ⟨d.1, hdC⟩
      simpa [g'] using hval
    · intro h
      funext d
      have hdA : d.1 ∈ A.image Subtype.val := by rw [hAimg]; exact d.2
      have hval := congrFun h ⟨d.1, hdA⟩
      simpa [g'] using hval
  have hbeq : rt.jointPredictionMass (B := S.B n) (hpos := S.hposAt n)
      (hE := S.hEAt n) (D := D) (hDI := hDI) (K := Kfun n) (h := h n)
      (δ := δ n) (τ := τ) (c0 := c0) (hphase := hphase n) (hU := hU)
      (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
      (hn := S.hnAt n) (ε := ε) (C := C) (hCI := hCI) g =
      rt.jointPredictionMass (B := S.B n) (hpos := S.hposAt n)
      (hE := S.hEAt n) (D := D) (hDI := hDI) (K := Kfun n) (h := h n)
      (δ := δ n) (τ := τ) (c0 := c0) (hphase := hphase n) (hU := hU)
      (uI := uI) (yI := yI) (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
      (hn := S.hnAt n) (ε := ε) (C := A.image Subtype.val) (hCI := hCI_A) g' := by
    unfold jointPredictionMass
    rw [hEv]
  have hb := rt.jointPredictionMass_le_jointConstant
    (B := S.B n) (hpos := S.hposAt n) (hE := S.hEAt n) (D := D)
    (hDI := hDI) (K := Kfun n) (h := h n) (δ := δ n) (τ := τ) (c0 := c0)
    (hphase := hphase n) (hUset := hU) (uI := uI) (yI := yI)
    (huU := huU) (hyB := hyB) (A := A) (hAD := hAD_A) (hyA := hyA)
    (huA := huA) (hBA := hBA) (huy := huy) (hH1std := hH1std)
    (hH2std := hH2std) (hnoCross := hnoCross) (hUA := hUA)
    (A1 := A1) (hyA1 := hyA1) (hA1 := hA1) (hH1 := hH1) (hH2 := hH2)
    (hnoCross1 := hnoCross1) (hCcomp := hCcomp) (hCI := hCI_A)
    (r1 := r1) (r2 := r2) (h12 := h12) (hr1 := hpred1A) (hr2 := hpred2A)
    (ε := ε) (hε := hε) (κ := κ) (hNr := S.nearRegular n)
    (hn := S.hnAt n) (hκ1 := hκ1) (g := g')
  rw [hbeq]
  exact hb.trans (le_of_lt hn)

lemma Bset_nonempty_of_components
    {D U : Finset V} (hDI : D ⊆ rt.I) (hU : U ∈ rt.components D)
    (hDne : D.Nonempty) : (rt.Bset U).Nonempty := by
  classical
  obtain ⟨u, huU⟩ := rt.component_nonempty hU
  obtain ⟨d, hdD⟩ := hDne
  have huI : u ∈ rt.I := (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hU huU)).1
  have hdI : d ∈ rt.I := hDI hdD
  have hdnotU : d ∉ U := by
    intro hdU
    have h := rt.component_subset_I_sdiff hU hdU
    exact (Finset.mem_sdiff.mp h).2 hdD
  obtain ⟨p, hp⟩ := rt.isTree.connected.exists_isPath u d
  have hpI := rt.support_subset_I huI hdI hp
  obtain ⟨a, haU, b, hbU, hab, hap, hbp⟩ :=
    Walk.exists_adj_of_mem_not_mem p huU hdnotU
  have hbI : b ∈ rt.I := hpI b hbp
  exact ⟨b, rt.mem_Bset.mpr ⟨hbI, hbU, a, haU, hab⟩⟩

set_option maxHeartbeats 4000000 in
lemma pending_Bset_card_ge_two
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (hind : ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
      (st : LeafRootedTree V'), st.m < rt.m → st.IsAdmissible lam →
      ∀ (K : ℕ), 0 < K → ∀ (κ' : ℝ), 1 ≤ κ' →
        EmbeddingProposition.{u, v} st K κ' lam)
    (hk : 0 < k)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ) (hτ : 0 < τ) (hc0 : 0 < c0)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hDne : D.Nonempty)
    (U : Finset V) (hU : U ∈ rt.components D) :
    2 ≤ (rt.Bset U).card := by
  classical
  by_contra hlt
  have hpos : 0 < (rt.Bset U).card :=
    Finset.card_pos.mpr (rt.Bset_nonempty_of_components hDI hU hDne)
  have hcard1 : (rt.Bset U).card = 1 := by omega
  exact rt.oneBoundary_sequence_phase_contradiction S hlam hκ hadm hind hk D hDI
    Kfun h δ τ c0 hτ hc0 hδ hphase U hU hcard1

set_option maxHeartbeats 4000000 in
lemma exists_leaf_interface
    {D : Finset V} (hDI : D ⊆ rt.I) (hDne : D.Nonempty) (hDneI : D ≠ rt.I)
    (hbound : ∀ U ∈ rt.components D, 2 ≤ (rt.Bset U).card)
    (lam : ℝ) (hadm : rt.IsAdmissible lam) :
    ∃ (C : Finset V) (hC : C ∈ rt.components (rt.I \ D))
      (hBcard : (rt.Bset C).card = 1)
      (Uset : Finset V) (hU : Uset ∈ rt.components D)
      (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
      (huy : rt.G.Adj uI.1 yI.1) (hyC : yI.1 ∈ C)
      (r1 r2 : ↥(rt.Rset D)), r1 ≠ r2 ∧
        rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI ∧
        rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI := by
  classical
  obtain ⟨C, hC, hBcard⟩ := rt.component_choice hDI hDne hDneI hbound
  have hCD : C ⊆ D := by
    have h := rt.component_subset_I_sdiff hC
    rwa [rt.sdiff_sdiff_eq_of_subset hDI] at h
  obtain ⟨u, huBset⟩ := Finset.card_eq_one.mp hBcard
  have huB : u ∈ rt.Bset C := by
    rw [huBset]
    simp
  have huID : u ∈ rt.I \ D := rt.component_Bset_subset_D (D := rt.I \ D) hC huB
  have huI : u ∈ rt.I := (Finset.mem_sdiff.mp huID).1
  obtain ⟨huI', huNotC, y, hyC, hyu⟩ := rt.mem_Bset.mp huB
  have yD : y ∈ D := hCD hyC
  have hyI : y ∈ rt.I := hDI yD
  obtain ⟨Uset, hU, huU⟩ := rt.exists_component_mem huID
  have hyNotU : y ∉ Uset := by
    intro hyU
    have h := rt.component_subset_I_sdiff hU hyU
    exact (Finset.mem_sdiff.mp h).2 yD
  have hyB : y ∈ rt.Bset Uset :=
    rt.mem_Bset.mpr ⟨hyI, hyNotU, u, huU, hyu.symm⟩
  have huy : rt.G.Adj u y := hyu.symm
  have hdR_ge : 2 ≤ rt.dR y := hadm.2.1 y hyI
  have hcard_lt : 1 < (nbrsIn rt.G y rt.R).card := by
    have h : 1 < rt.dR y := by omega
    simpa [LeafRootedTree.dR] using h
  obtain ⟨r1V, hr1mem, r2V, hr2mem, hrne⟩ := Finset.one_lt_card.mp hcard_lt
  have hr1parts := mem_nbrsIn.mp hr1mem
  have hr2parts := mem_nbrsIn.mp hr2mem
  have hr1Rset : r1V ∈ rt.Rset D := by
    rw [rt.mem_Rset]
    exact ⟨hr1parts.2, y, yD, hr1parts.1⟩
  have hr2Rset : r2V ∈ rt.Rset D := by
    rw [rt.mem_Rset]
    exact ⟨hr2parts.2, y, yD, hr2parts.1⟩
  let r1 : ↥(rt.Rset D) := ⟨r1V, hr1Rset⟩
  let r2 : ↥(rt.Rset D) := ⟨r2V, hr2Rset⟩
  have h12 : r1 ≠ r2 := by
    intro h
    exact hrne (congrArg Subtype.val h)
  have hr1adj : rt.G.Adj r1.1 y := hr1parts.1.symm
  have hr2adj : rt.G.Adj r2.1 y := hr2parts.1.symm
  have hr1parent : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = ⟨y, hyI⟩ := by
    apply Subtype.ext
    exact (rt.eq_rootParent_of_adj (r := ⟨r1.1, rt.Rset_subset_R D r1.2⟩) hr1adj).symm
  have hr2parent : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = ⟨y, hyI⟩ := by
    apply Subtype.ext
    exact (rt.eq_rootParent_of_adj (r := ⟨r2.1, rt.Rset_subset_R D r2.2⟩) hr2adj).symm
  refine ⟨C, hC, hBcard, Uset, hU, ⟨u, huI⟩, ⟨y, hyI⟩, huU, hyB, huy, hyC,
    r1, r2, h12, hr1parent, hr2parent⟩

set_option maxHeartbeats 8000000 in
theorem Dstar_ne_of_leaf_component
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hκ1 : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (ε : ℝ) (hε : 0 < ε)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).expect
        (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j))
          (h (f j)) yI
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j))))
    (C : Finset V) (hC : C ∈ rt.components (rt.I \ D))
    (hBcard : (rt.Bset C).card = 1) (hyC : yI.1 ∈ C) :
    Dstar ≠ D := by
  classical
  have hJointC := rt.hJointC_of_leaf_component S hκ1 hadm D hDI Kfun h δ τ c0
    hphase ε hε hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 C hC hBcard hyC
  have hJointCf : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ j : ℕ in Filter.atTop,
      ∀ g : (↥rt.R → S.W (f j)) → (↥C → S.W (f j)),
        rt.jointPredictionMass (B := S.B (f j)) (hpos := S.hposAt (f j))
          (hE := S.hEAt (f j)) (D := D) (hDI := hDI) (K := Kfun (f j))
          (h := h (f j)) (δ := δ (f j)) (τ := τ) (c0 := c0)
          (hphase := hphase (f j)) (hU := hU) (uI := uI) (yI := yI)
          (huU := huU) (hyB := hyB) (r1 := r1) (r2 := r2)
          (hn := S.hnAt (f j)) (ε := ε) (C := C)
          (hCI := (rt.component_subset_I_sdiff hC).trans Finset.sdiff_subset) g ≤ ε' := by
    intro ε' hε'
    have h := hJointC ε' hε'
    exact (StrictMono.tendsto_atTop hf).eventually h
  exact rt.Dstar_ne_of_jointPrediction S D hDI Kfun h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 ε f Dstar hDstarD gstar c1 hc1 hpos C hC hJointCf

set_option maxHeartbeats 16000000 in
theorem exists_strict_successor_initial
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ1 : 1 ≤ κ) (hadm : rt.IsAdmissible lam) :
    ∃ (S' : CounterexampleSequence.{u} rt k κ lam) (Dstar : Finset V)
      (hDstarD : Dstar ⊆ rt.I) (hDstar_ne : Dstar ≠ rt.I)
      (Kfun' : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S'.W n) rt J)
      (h' : ∀ n : ℕ, rt.PhaseWeights (S'.W n))
      (δ' : ℕ → ℝ) (τ' c0' : ℝ),
      0 < τ' ∧ 0 < c0' ∧ (∀ n : ℕ, 0 < δ' n) ∧
      Filter.Tendsto δ' Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, rt.IsPhase (S'.B n) (S'.hposAt n) (S'.hEAt n) Dstar hDstarD
        (Kfun' n) (h' n) (δ' n) τ' c0') := by
  classical
  obtain ⟨f, Dstar, hDstar, gstar, c1, hf, hle, hc1, hDneI, a, δ',
    ha, hδ'0, hδ't, hphase'⟩ :=
    rt.exists_initial_successor_phase S hlam hκ1 hadm
  let S' : CounterexampleSequence.{u} rt k κ lam := S.subsequence f hle
  let Kfun' : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S'.W n) rt J :=
    fun n J => rt.initialNewKernel (S.B (f n)) (S.hposAt (f n)) (S.hnAt (f n)) J
  let h' : ∀ n : ℕ, rt.PhaseWeights (S'.W n) :=
    fun n => rt.initialNewWeightTrunc (S.B (f n)) (S.hposAt (f n)) (S.hEAt (f n))
      (S.hnAt (f n)) Dstar
      (S.acceptanceEventAt (f n) ∩
        LeafCondition.xAssignEvent rt Dstar hDstar (gstar n))
      (rt.innerPhaseLaw (S.B (f n)) (S.hposAt (f n)) (S.hEAt (f n)) Dstar
        (rt.initialNewKernel (S.B (f n)) (S.hposAt (f n)) (S.hnAt (f n))))
      (δ' n)
  refine ⟨S', Dstar, hDstar, hDneI, Kfun', h', δ', a, c1 / 2, ha,
    by linarith, hδ'0, hδ't, ?_⟩
  intro n
  exact hphase' n

set_option maxHeartbeats 32000000 in
theorem exists_strict_successor_step
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ1 : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (hind : ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
      (st : LeafRootedTree V'), st.m < rt.m → st.IsAdmissible lam →
      ∀ (K : ℕ), 0 < K → ∀ (κ' : ℝ), 1 ≤ κ' →
        EmbeddingProposition.{u, v} st K κ' lam)
    (hk : 0 < k)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hτ : 0 < τ) (hc0 : 0 < c0)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hDne : D.Nonempty) (hDneI : D ≠ rt.I) :
    ∃ (S' : CounterexampleSequence.{u} rt k κ lam) (Dstar : Finset V)
      (hDstarD : Dstar ⊆ D) (hDstar_ne : Dstar ≠ D)
      (Kfun' : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S'.W n) rt J)
      (h' : ∀ n : ℕ, rt.PhaseWeights (S'.W n))
      (δ' : ℕ → ℝ) (τ' c0' : ℝ),
      0 < τ' ∧ 0 < c0' ∧ (∀ n : ℕ, 0 < δ' n) ∧
      Filter.Tendsto δ' Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, rt.IsPhase (S'.B n) (S'.hposAt n) (S'.hEAt n) Dstar
        (hDstarD.trans hDI) (Kfun' n) (h' n) (δ' n) τ' c0') := by
  classical
  have hbound : ∀ U ∈ rt.components D, 2 ≤ (rt.Bset U).card := by
    intro U hU
    exact rt.pending_Bset_card_ge_two S hlam hκ1 hadm hind hk D hDI Kfun h δ
      τ c0 hτ hc0 hδ hphase hDne U hU
  obtain ⟨C, hC, hBcard, Uset, hU, uI, yI, huU, hyB, huy, hyC,
    r1, r2, h12, hr1, hr2⟩ :=
    rt.exists_leaf_interface hDI hDne hDneI hbound lam hadm
  let ε : ℝ := c0 / 4
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  have hc02 : 0 < c0 - 2 * ε := by
    dsimp only [ε]
    linarith
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hbpos : ∀ n : ℕ, 0 < b n := by
    intro n
    dsimp only [b]
    positivity
  have hb0 : Filter.Tendsto b Filter.atTop (nhds 0) := by
    simpa only [b] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hκpos : 0 < κ := by linarith
  obtain ⟨f, hf, hle, Dstar, hDstarD, gstar, c1, hc1, hpos, branch⟩ :=
    rt.exists_successor_phase_of_old_bound_accepted_of_tendsto S hlam hκpos
      hadm D hDI Kfun h δ τ c0 hphase hτ hδ hU uI yI huU hyB r1 r2
      h12 huy hr1 hr2 ε hε hc02 b hbpos hb0
  have hDstar_ne : Dstar ≠ D :=
    rt.Dstar_ne_of_leaf_component S hκ1 hadm D hDI Kfun h δ τ c0 hphase
      ε hε hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 f hf Dstar hDstarD
      gstar c1 hc1 hpos C hC hBcard hyC
  let S' : CounterexampleSequence.{u} rt k κ lam := S.subsequence f hle
  let H : ∀ n : ℕ, Finset (rt.ExtSample (S.W (f n)) Uset yI) :=
    fun n => rt.supportEvent (S.B (f n)) (S.hposAt (f n)) (S.hEAt (f n))
      D hDI (Kfun (f n)) (h (f n)) τ ε hU uI yI huU hyB
      (Dstar := Dstar) (hDstarD.trans hDI) (gstar n)
  let hOf : (ℕ → ℝ) → ∀ n : ℕ, rt.PhaseWeights (S'.W n) :=
    fun δ' n => rt.acceptedLocalWeightTrunc (S.B (f n)) (S.hposAt (f n))
      (S.hEAt (f n)) D hDI (Kfun (f n)) (h (f n)) (δ (f n)) τ c0
      (hphase (f n)) hU uI yI huU hyB r1 r2 (S.hnAt (f n)) Dstar (H n) (δ' n)
  by_cases hy : yI.1 ∈ Dstar
  · obtain ⟨a, δ', ha, hδ'0, hδ't, hphase'⟩ := branch.2 hy
    let K' : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S'.W n) rt J :=
      fun n J => rt.newRootKernelMarginal (S.B (f n)) (S.hposAt (f n))
        (S.hnAt (f n)) D J (Kfun (f n))
    refine ⟨S', Dstar, hDstarD, hDstar_ne, K', hOf δ', δ', a, c1 / 2,
      ha, by linarith, hδ'0, hδ't, ?_⟩
    intro n
    exact hphase' n
  · obtain ⟨a, δ', ha, hδ'0, hδ't, hphase'⟩ := branch.1 hy
    let K' : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S'.W n) rt J :=
      fun n J => rt.newRootKernelSelected (S.B (f n)) (S.hposAt (f n))
        (S.hEAt (f n)) D hDI (Kfun (f n)) (h (f n)) (δ (f n)) τ c0
        (hphase (f n)) hU uI yI huU hyB r1 r2 (S.hnAt (f n)) Dstar J
    refine ⟨S', Dstar, hDstarD, hDstar_ne, K', hOf δ', δ', a, c1 / 2,
      ha, by linarith, hδ'0, hδ't, ?_⟩
    intro n
    exact hphase' n

set_option maxHeartbeats 32000000 in
theorem phase_reduction_false
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ1 : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (hind : ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
      (st : LeafRootedTree V'), st.m < rt.m → st.IsAdmissible lam →
      ∀ (K : ℕ), 0 < K → ∀ (κ' : ℝ), 1 ≤ κ' →
        EmbeddingProposition.{u, v} st K κ' lam)
    (hk : 0 < k)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hτ : 0 < τ) (hc0 : 0 < c0)
    (hδpos : ∀ n : ℕ, 0 < δ n)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0) : False := by
  classical
  let M : ℕ → Prop := fun n =>
    ∀ (S : CounterexampleSequence.{u} rt k κ lam) (D : Finset V),
      D.card = n →
      ∀ (hDI : D ⊆ rt.I)
        (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
        (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
        (δ : ℕ → ℝ) (τ c0 : ℝ),
        0 < τ → 0 < c0 → (∀ n : ℕ, 0 < δ n) →
        Filter.Tendsto δ Filter.atTop (nhds 0) →
        (∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
          (Kfun n) (h n) (δ n) τ c0) → False
  have hM : ∀ n, M n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S D hcard hDI Kfun h δ τ c0 hτ hc0 hδpos hδ hphase
      by_cases hDempty : D = ∅
      · subst hDempty
        exact rt.terminal_phase_contradiction S Kfun h δ τ c0 hτ hδpos hδ
          hphase hk
      · have hDnonempty : D.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hDempty
        by_cases hDneI : D = rt.I
        · obtain ⟨S', Dstar, hDstarD, hDstar_ne, Kfun', h', δ', τ', c0',
            hτ', hc0', hδ'pos, hδ', hphase'⟩ :=
            rt.exists_strict_successor_initial S hlam hκ1 hadm
          have hss : Dstar ⊂ D := by
            rw [hDneI]
            exact Finset.ssubset_iff_subset_ne.mpr ⟨hDstarD, hDstar_ne⟩
          have hcard_lt : Dstar.card < D.card := Finset.card_lt_card hss
          rw [hcard] at hcard_lt
          exact ih Dstar.card hcard_lt S' Dstar rfl hDstarD Kfun' h' δ' τ'
            c0' hτ' hc0' hδ'pos hδ' hphase'
        · obtain ⟨S', Dstar, hDstarD, hDstar_ne, Kfun', h', δ', τ', c0',
            hτ', hc0', hδ'pos, hδ', hphase'⟩ :=
            rt.exists_strict_successor_step S hlam hκ1 hadm hind hk D hDI
              Kfun h δ τ c0 hphase hτ hc0 hδ hDnonempty hDneI
          have hss : Dstar ⊂ D :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hDstarD, hDstar_ne⟩
          have hcard_lt : Dstar.card < D.card := Finset.card_lt_card hss
          rw [hcard] at hcard_lt
          exact ih Dstar.card hcard_lt S' Dstar rfl (hDstarD.trans hDI)
            Kfun' h' δ' τ' c0' hτ' hc0' hδ'pos hδ' hphase'
  exact hM D.card S D rfl hDI Kfun h δ τ c0 hτ hc0 hδpos hδ hphase

end LeafRootedTree

end LeafCondition
