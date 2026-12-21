import LeafCondition.PhaseInterface
import LeafCondition.PhaseGeometry
import LeafCondition.PhaseOutside
import Mathlib

/-! # Tree-homomorphism mass across a three-way vertex partition

Let the vertex set be partitioned into \(S\), \(R\), and \(Z\), with no edges
between \(S\) and \(R\).  Then the tree-homomorphism mass factorises into a
factor depending on \((x|_S,x|_Z)\), a factor depending on \((x|_R,x|_Z)\),
and a weight depending only on \(x|_Z\).  This is the inner-tree input for the
separator conditional independence used in the second half of `lem:outside`.
-/

namespace LeafCondition

noncomputable def piSplit {ι : Type*} {X : ι → Type*} (p : ι → Prop) [DecidablePred p] :
    (∀ i, X i) ≃ (∀ i : {i // p i}, X i.1) × (∀ i : {i // ¬ p i}, X i.1) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun ab i := if h : p i then ab.1 ⟨i, h⟩ else ab.2 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : p i <;> simp [h]
  right_inv ab := by
    ext i
    · simp [i.2]
    · simp [i.2]

lemma piSplit_symm_apply_of {ι : Type*} {X : ι → Type*} (p : ι → Prop)
    [DecidablePred p] (yS : ∀ i : {i // p i}, X i.1)
    (yC : ∀ i : {i // ¬ p i}, X i.1) (i : ι) (h : p i) :
    ((LeafCondition.piSplit (X := X) p).symm (yS, yC)) i = yS ⟨i, h⟩ := by
  classical
  change (if h' : p i then yS ⟨i, h'⟩ else yC ⟨i, h'⟩) = yS ⟨i, h⟩
  rw [dif_pos h]

lemma piSplit_symm_apply_not {ι : Type*} {X : ι → Type*} (p : ι → Prop)
    [DecidablePred p] (yS : ∀ i : {i // p i}, X i.1)
    (yC : ∀ i : {i // ¬ p i}, X i.1) (i : ι) (h : ¬ p i) :
    ((LeafCondition.piSplit (X := X) p).symm (yS, yC)) i = yC ⟨i, h⟩ := by
  classical
  change (if h' : p i then yS ⟨i, h'⟩ else yC ⟨i, h'⟩) = yC ⟨i, h⟩
  rw [dif_neg h]

lemma condProb_map_equiv_image {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (e : α ≃ β)
    (s t : Finset α) :
    LeafCondition.condProb (p.map e) (s.image e) (t.image e) =
      LeafCondition.condProb p s t := by
  classical
  have hpre : ∀ S : Finset α, (p.map e).prob (S.image e) = p.prob S := by
    intro S
    rw [← FinProb.prob_preimage_eq_map_prob p e (S.image e)]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨s, hs, hse⟩
      have h := e.injective hse
      simpa [h] using hs
    · intro ha
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  unfold LeafCondition.condProb
  rw [← Finset.image_inter s t e.injective]
  rw [hpre (s ∩ t), hpre s]

lemma prob_map_equiv_image {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (e : α ≃ β)
    (S : Finset α) :
    (p.map e).prob (S.image e) = p.prob S := by
  classical
  rw [← FinProb.prob_preimage_eq_map_prob p e (S.image e)]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨s, hs, hse⟩
    have h := e.injective hse
    simpa [h] using hs
  · intro ha
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

namespace LeafRootedTree

open Finset
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (rt : LeafRootedTree V)

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 10000000 in
lemma innerMass_partition
    (B : BipartiteHost U)
    (S R Z : Finset ↥rt.I)
    (hpartition : S ∪ R ∪ Z = Finset.univ)
    (hdisjSR : Disjoint S R) (hdisjSZ : Disjoint S Z) (hdisjRZ : Disjoint R Z)
    (hnoSR : ∀ u ∈ S, ∀ v ∈ R, ¬ (innerGraph rt).Adj u v)
    (x : ↥rt.I → U) :
    treeHomMass (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x =
      (if IsClassHom ((innerGraph rt).induce (↑(S ∪ Z) : Set ↥rt.I))
          (fun v : ↥(↑(S ∪ Z) : Set ↥rt.I) => rt.colour v.1.1) B
          (fun v : ↥(↑(S ∪ Z) : Set ↥rt.I) => x v.1)
        then ∏ v ∈ S,
          (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
        else 0) *
      (if IsClassHom ((innerGraph rt).induce (↑(R ∪ Z) : Set ↥rt.I))
          (fun v : ↥(↑(R ∪ Z) : Set ↥rt.I) => rt.colour v.1.1) B
          (fun v : ↥(↑(R ∪ Z) : Set ↥rt.I) => x v.1)
        then ∏ v ∈ R,
          (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
        else 0) *
      (∏ v ∈ Z,
        (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))) := by
  classical
  let w : ↥rt.I → ℝ := fun v =>
    (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
  let SZ : Finset ↥rt.I := S ∪ Z
  let RZ : Finset ↥rt.I := R ∪ Z
  let SGood : Prop := IsClassHom ((innerGraph rt).induce (↑SZ : Set ↥rt.I))
    (fun v : ↥(↑SZ : Set ↥rt.I) => rt.colour v.1.1) B
    (fun v : ↥(↑SZ : Set ↥rt.I) => x v.1)
  let RGood : Prop := IsClassHom ((innerGraph rt).induce (↑RZ : Set ↥rt.I))
    (fun v : ↥(↑RZ : Set ↥rt.I) => rt.colour v.1.1) B
    (fun v : ↥(↑RZ : Set ↥rt.I) => x v.1)
  change treeHomMass (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x =
    (if SGood then ∏ v ∈ S, w v else 0) *
    (if RGood then ∏ v ∈ R, w v else 0) *
    (∏ v ∈ Z, w v)
  have hgood : IsClassHom (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x ↔
      SGood ∧ RGood := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro v
          exact h.1 v.1
        · intro u v huv
          exact h.2 huv
      · refine ⟨?_, ?_⟩
        · intro v
          exact h.1 v.1
        · intro u v huv
          exact h.2 huv
    · rintro ⟨hS, hR⟩
      refine ⟨?_, ?_⟩
      · intro v
        have hv : v ∈ S ∪ R ∪ Z := by
          rw [hpartition]
          exact Finset.mem_univ v
        rcases Finset.mem_union.mp hv with hv12 | hvZ
        · rcases Finset.mem_union.mp hv12 with hvS | hvR
          · exact hS.1 ⟨v, Finset.mem_union_left Z hvS⟩
          · exact hR.1 ⟨v, Finset.mem_union_left Z hvR⟩
        · exact hS.1 ⟨v, Finset.mem_union_right S hvZ⟩
      · intro u v huv
        have hu : u ∈ S ∪ R ∪ Z := by
          rw [hpartition]
          exact Finset.mem_univ u
        have hv : v ∈ S ∪ R ∪ Z := by
          rw [hpartition]
          exact Finset.mem_univ v
        by_cases huS : u ∈ S
        · have hvR : v ∉ R := by
            intro hvR
            exact hnoSR u huS v hvR huv
          rcases Finset.mem_union.mp hv with hv12 | hvZ
          · rcases Finset.mem_union.mp hv12 with hvS | hvR'
            · exact hS.2 (show ((innerGraph rt).induce (↑SZ : Set ↥rt.I)).Adj
                ⟨u, Finset.mem_union_left Z huS⟩
                ⟨v, Finset.mem_union_left Z hvS⟩ from huv)
            · exact (hvR hvR').elim
          · exact hS.2 (show ((innerGraph rt).induce (↑SZ : Set ↥rt.I)).Adj
              ⟨u, Finset.mem_union_left Z huS⟩
              ⟨v, Finset.mem_union_right S hvZ⟩ from huv)
        · have huRZ : u ∈ R ∪ Z := by
            rcases Finset.mem_union.mp hu with hu12 | huZ
            · rcases Finset.mem_union.mp hu12 with huS' | huR
              · exact (huS huS').elim
              · exact Finset.mem_union_left Z huR
            · exact Finset.mem_union_right R huZ
          rcases Finset.mem_union.mp huRZ with huR | huZ
          · have hvS : v ∉ S := by
              intro hvS
              exact hnoSR v hvS u huR huv.symm
            rcases Finset.mem_union.mp hv with hv12 | hvZ
            · rcases Finset.mem_union.mp hv12 with hvS' | hvR'
              · exact (hvS hvS').elim
              · exact hR.2 (show ((innerGraph rt).induce (↑RZ : Set ↥rt.I)).Adj
                  ⟨u, Finset.mem_union_left Z huR⟩
                  ⟨v, Finset.mem_union_left Z hvR'⟩ from huv)
            · exact hR.2 (show ((innerGraph rt).induce (↑RZ : Set ↥rt.I)).Adj
                ⟨u, Finset.mem_union_left Z huR⟩
                ⟨v, Finset.mem_union_right R hvZ⟩ from huv)
          · by_cases hvS : v ∈ S
            · exact hS.2 (show ((innerGraph rt).induce (↑SZ : Set ↥rt.I)).Adj
                ⟨u, Finset.mem_union_right S huZ⟩
                ⟨v, Finset.mem_union_left Z hvS⟩ from huv)
            · have hvRZ : v ∈ R ∪ Z := by
                rcases Finset.mem_union.mp hv with hv12 | hvZ
                · rcases Finset.mem_union.mp hv12 with hvS' | hvR'
                  · exact (hvS hvS').elim
                  · exact Finset.mem_union_left Z hvR'
                · exact Finset.mem_union_right R hvZ
              rcases Finset.mem_union.mp hvRZ with hvR | hvZ
              · exact hR.2 (show ((innerGraph rt).induce (↑RZ : Set ↥rt.I)).Adj
                  ⟨u, Finset.mem_union_right R huZ⟩
                  ⟨v, Finset.mem_union_left Z hvR⟩ from huv)
              · exact hS.2 (show ((innerGraph rt).induce (↑SZ : Set ↥rt.I)).Adj
                  ⟨u, Finset.mem_union_right S huZ⟩
                  ⟨v, Finset.mem_union_right S hvZ⟩ from huv)
  have hdisj12 : Disjoint (S ∪ R) Z := by
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjSZ, hdisjRZ⟩
  have hprod : rawWeight (innerGraph rt) B x =
      (∏ v ∈ S, w v) * (∏ v ∈ R, w v) * (∏ v ∈ Z, w v) := by
    unfold rawWeight
    conv_lhs => rw [← hpartition]
    rw [Finset.prod_union hdisj12, Finset.prod_union hdisjSR]
  by_cases hS : SGood
  · by_cases hR : RGood
    · have hwhole : IsClassHom (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x :=
        hgood.mpr ⟨hS, hR⟩
      unfold treeHomMass
      rw [if_pos hwhole, hprod]
      rw [if_pos hS, if_pos hR]
    · have hwhole : ¬ IsClassHom (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x :=
        fun h => hR (hgood.mp h).2
      unfold treeHomMass
      rw [if_neg hwhole]
      rw [if_neg hR]
      simp
  · have hwhole : ¬ IsClassHom (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x :=
      fun h => hS (hgood.mp h).1
    unfold treeHomMass
    rw [if_neg hwhole]
    rw [if_neg hS]
    simp

noncomputable def blockInS (D : Finset V) (S : Finset ↥rt.I) :
    rt.BlockIndex D → Prop
  | Sum.inl J => J.1 ⊆ S.image Subtype.val
  | Sum.inr r =>
      (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ S.image Subtype.val

noncomputable instance blockInSDecidable (D : Finset V) (S : Finset ↥rt.I) :
    DecidablePred (rt.blockInS D S) :=
  fun _ => Classical.propDecidable _

noncomputable def blockMass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U)
    (y : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (b : rt.BlockIndex D) : ℝ :=
  (rt.blockDist B hpos D K x b).mass (y b)

set_option maxHeartbeats 8000000 in
lemma innerPhaseLaw_mass_blocks
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U)
    (y : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :
    (rt.innerPhaseLaw B hpos hE D K).mass
        (x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm y) =
      (rt.innerLaw B hpos hE).mass x *
        ∏ b : rt.BlockIndex D, rt.blockMass B hpos D K x y b := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  have hphase := rt.phaseLaw_mass B hpos D K (rt.innerLaw B hpos hE) x (e.symm y)
  have hroot := rt.rootLaw_mass B hpos D K x (e.symm y)
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  unfold innerPhaseLaw
  rw [hphase, hroot]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  simp only [blockMass]
  rw [hy]

abbrev BlockPhase (U : Type*) (D : Finset V) :=
  (↥rt.I → U) × (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)

noncomputable def phaseBlockEquiv (U : Type*) (D : Finset V) :
    rt.Sample U ≃ BlockPhase (rt := rt) U D :=
  Equiv.prodCongr (Equiv.refl (↥rt.I → U))
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D))

noncomputable def phaseLawBlock (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J) :
    FinProb (BlockPhase (rt := rt) U D) :=
  (rt.innerPhaseLaw B hpos hE D K).map (rt.phaseBlockEquiv U D)

lemma phaseLawBlock_mass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U)
    (y : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :
    (rt.phaseLawBlock B hpos hE D K).mass (x, y) =
      (rt.innerPhaseLaw B hpos hE D K).mass
        (x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm y) := by
  classical
  rw [phaseLawBlock, FinProb.map_equiv_mass]
  rfl

private noncomputable def subtypeNotSUnionEquiv
    (S R Z : Finset ↥rt.I) (hSR : Disjoint S R) (hSZ : Disjoint S Z)
    (hRZ : Disjoint R Z) (hpart : S ∪ R ∪ Z = Finset.univ) :
    {v : ↥rt.I // v ∉ S} ≃ ↥(R ∪ Z) where
  toFun v := ⟨v.1, by
    have hv : v.1 ∈ S ∪ R ∪ Z := by
      rw [hpart]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hv with hvSR | hvZ
    · rcases Finset.mem_union.mp hvSR with hvS | hvR
      · exact (v.2 hvS).elim
      · exact Finset.mem_union_left _ hvR
    · exact Finset.mem_union_right _ hvZ⟩
  invFun w := ⟨w.1, by
    rcases Finset.mem_union.mp w.2 with hR | hZ
    · intro hS
      exact Finset.disjoint_left.mp hSR hS hR
    · intro hS
      exact Finset.disjoint_left.mp hSZ hS hZ⟩
  left_inv v := by
    apply Subtype.ext
    rfl
  right_inv w := by
    apply Subtype.ext
    rfl

private noncomputable def subtypeRInUnionEquiv (R Z : Finset ↥rt.I) :
    {v : ↥(R ∪ Z) // v.1 ∈ R} ≃ ↥R where
  toFun v := ⟨v.1.1, v.2⟩
  invFun r := ⟨⟨r.1, Finset.mem_union_left _ r.2⟩, r.2⟩
  left_inv v := by
    apply Subtype.ext
    rfl
  right_inv r := by
    apply Subtype.ext
    rfl

private noncomputable def subtypeZInUnionEquiv (R Z : Finset ↥rt.I)
    (hRZ : Disjoint R Z) :
    {v : ↥(R ∪ Z) // v.1 ∉ R} ≃ ↥Z where
  toFun v := ⟨v.1.1, by
    rcases Finset.mem_union.mp v.1.2 with hR | hZ
    · exact (v.2 hR).elim
    · exact hZ⟩
  invFun z := ⟨⟨z.1, Finset.mem_union_right _ z.2⟩, by
    intro hR
    exact Finset.disjoint_left.mp hRZ hR z.2⟩
  left_inv v := by
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl

noncomputable def xPartEquiv
    (S R Z : Finset ↥rt.I) (hSR : Disjoint S R) (hSZ : Disjoint S Z)
    (hRZ : Disjoint R Z) (hpart : S ∪ R ∪ Z = Finset.univ) :
    (↥rt.I → U) ≃ (↥S → U) × ((↥R → U) × (↥Z → U)) :=
  let eNotS := rt.subtypeNotSUnionEquiv S R Z hSR hSZ hRZ hpart
  let eR := rt.subtypeRInUnionEquiv R Z
  let eZ := rt.subtypeZInUnionEquiv R Z hRZ
  let e1 := (LeafCondition.piSplit (fun v : ↥rt.I => v ∈ S)).trans
    (Equiv.prodCongr (Equiv.refl (↥S → U)) (Equiv.arrowCongr eNotS (Equiv.refl U)))
  let e2 := (LeafCondition.piSplit (fun v : ↥(R ∪ Z) => v.1 ∈ R)).trans
    (Equiv.prodCongr (Equiv.arrowCongr eR (Equiv.refl U))
      (Equiv.arrowCongr eZ (Equiv.refl U)))
  e1.trans (Equiv.prodCongr (Equiv.refl (↥S → U)) e2)

lemma xPartEquiv_fst (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (x : ↥rt.I → W) :
    (rt.xPartEquiv (U := W) S R Z hSR hSZ hRZ hpart x).1 =
      (fun v : ↥S => x v.1) := by
  rfl

lemma xPartEquiv_snd (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (x : ↥rt.I → W) :
    (rt.xPartEquiv (U := W) S R Z hSR hSZ hRZ hpart x).2.1 =
      (fun v : ↥R => x v.1) := by
  rfl

lemma xPartEquiv_thd (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (x : ↥rt.I → W) :
    (rt.xPartEquiv (U := W) S R Z hSR hSZ hRZ hpart x).2.2 =
      (fun v : ↥Z => x v.1) := by
  rfl

noncomputable def xFiberEquiv
    (S R Z : Finset ↥rt.I) (hSR : Disjoint S R) (hSZ : Disjoint S Z)
    (hRZ : Disjoint R Z) (hpart : S ∪ R ∪ Z = Finset.univ)
    (z : ↥Z → U) :
    {x : ↥rt.I → U // (fun v : ↥Z => x v.1) = z} ≃
      (↥S → U) × (↥R → U) := by
  classical
  let e := rt.xPartEquiv (U := U) S R Z hSR hSZ hRZ hpart
  have hcomp : ∀ x : ↥rt.I → U, (e x).2.2 = (fun v : ↥Z => x v.1) := by
    intro x
    rfl
  let toFun : {x : ↥rt.I → U // (fun v : ↥Z => x v.1) = z} →
      (↥S → U) × (↥R → U) :=
    fun x => ((e x.1).1, (e x.1).2.1)
  let invFun : (↥S → U) × (↥R → U) →
      {x : ↥rt.I → U // (fun v : ↥Z => x v.1) = z} := by
    intro q
    refine ⟨e.symm (q.1, q.2, z), ?_⟩
    have h := e.apply_symm_apply (q.1, q.2, z)
    have hZ : (e (e.symm (q.1, q.2, z))).2.2 = z := by
      exact congrArg (fun t : (↥S → U) × ((↥R → U) × (↥Z → U)) => t.2.2) h
    rw [← hcomp]
    exact hZ
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    have hxZ : (e x.1).2.2 = z := by
      rw [hcomp x.1]
      exact x.2
    have hpair : ((e x.1).1, (e x.1).2.1, z) = e x.1 := by
      rcases h : e x.1 with ⟨a, b, c⟩
      have hcz : c = z := by
        rw [h] at hxZ
        exact hxZ
      simp [hcz]
    calc e.symm ((e x.1).1, (e x.1).2.1, z)
        = e.symm (e x.1) := by rw [hpair]
      _ = x.1 := e.symm_apply_apply x.1
  · intro q
    have h := e.apply_symm_apply (q.1, q.2, z)
    simpa [toFun, invFun] using
      congrArg (fun t : (↥S → U) × ((↥R → U) × (↥Z → U)) =>
        (t.1, t.2.1)) h

lemma xFiberEquiv_symm_fst (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (xS : ↥S → W) (xR : ↥R → W) :
    (fun v : ↥S =>
      (rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z).symm (xS, xR) |>.1 v.1) =
      xS := by
  classical
  let eX := rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z
  have h := eX.apply_symm_apply (xS, xR)
  have hcomp : (eX (eX.symm (xS, xR))).1 =
      (fun v : ↥S => (eX.symm (xS, xR)).1 v.1) := by
    rfl
  have h1 := congrArg (fun t : (↥S → W) × (↥R → W) => t.1) h
  rw [hcomp] at h1
  simpa using h1

lemma xFiberEquiv_symm_snd (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (xS : ↥S → W) (xR : ↥R → W) :
    (fun v : ↥R =>
      (rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z).symm (xS, xR) |>.1 v.1) =
      xR := by
  classical
  let eX := rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z
  have h := eX.apply_symm_apply (xS, xR)
  have hcomp : (eX (eX.symm (xS, xR))).2 =
      (fun v : ↥R => (eX.symm (xS, xR)).1 v.1) := by
    rfl
  have h1 := congrArg (fun t : (↥S → W) × (↥R → W) => t.2) h
  rw [hcomp] at h1
  simpa using h1

lemma xFiberEquiv_apply_fst (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (p : {x : ↥rt.I → W // (fun v : ↥Z => x v.1) = z}) :
    (rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z p).1 =
      (fun v : ↥S => p.1 v.1) := by
  change (rt.xPartEquiv (U := W) S R Z hSR hSZ hRZ hpart p.1).1 = _
  exact rt.xPartEquiv_fst W S R Z hSR hSZ hRZ hpart p.1

lemma xFiberEquiv_apply_snd (W : Type*) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (p : {x : ↥rt.I → W // (fun v : ↥Z => x v.1) = z}) :
    (rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z p).2 =
      (fun v : ↥R => p.1 v.1) := by
  change (rt.xPartEquiv (U := W) S R Z hSR hSZ hRZ hpart p.1).2.1 = _
  exact rt.xPartEquiv_snd W S R Z hSR hSZ hRZ hpart p.1

abbrev SideS (W : Type*) (D : Finset V) (S : Finset ↥rt.I) :=
  (↥S → W) ×
    (∀ b : {b : rt.BlockIndex D // rt.blockInS D S b},
      ↥(rt.rootBlockIndex D b) → W)

abbrev SideC (W : Type*) (D : Finset V) (S R : Finset ↥rt.I) :=
  (↥R → W) ×
    (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D S b},
      ↥(rt.rootBlockIndex D b) → W)

set_option maxHeartbeats 20000000 in
noncomputable def phaseFiberSplitEquiv
    (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W) :
    {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z} ≃
      SideS (rt := rt) W D S × SideC (rt := rt) W D S R := by
  classical
  let eX := rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z
  let eY := LeafCondition.piSplit
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → W)
    (fun b : rt.BlockIndex D => rt.blockInS D S b)
  let toFun : {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z} →
      SideS (rt := rt) W D S × SideC (rt := rt) W D S R :=
    fun p =>
      let qx := eX ⟨p.1.1, p.2⟩
      let qy := eY p.1.2
      ((qx.1, qy.1), (qx.2, qy.2))
  let invFun : SideS (rt := rt) W D S × SideC (rt := rt) W D S R →
      {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z} :=
    fun q =>
      let x := eX.symm (q.1.1, q.2.1)
      let y := eY.symm (q.1.2, q.2.2)
      ⟨(x.1, y), x.2⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · have hx := congrArg Subtype.val (eX.symm_apply_apply ⟨p.1.1, p.2⟩)
      simpa [toFun, invFun] using hx
    · have hy := eY.symm_apply_apply p.1.2
      simpa [toFun, invFun] using hy
  · intro q
    apply Prod.ext
    · apply Prod.ext
      · have hx := eX.apply_symm_apply (q.1.1, q.2.1)
        exact congrArg (fun t => t.1) hx
      · have hy := eY.apply_symm_apply (q.1.2, q.2.2)
        exact congrArg (fun t => t.1) hy
    · apply Prod.ext
      · have hx := eX.apply_symm_apply (q.1.1, q.2.1)
        exact congrArg (fun t => t.2) hx
      · have hy := eY.apply_symm_apply (q.1.2, q.2.2)
        exact congrArg (fun t => t.2) hy

lemma phaseFiberSplitEquiv_symm_xS
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (α : SideS (rt := rt) W D S) (β : SideC (rt := rt) W D S R) :
    (fun v : ↥S =>
      ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).1.1 v.1) =
      α.1 := by
  classical
  dsimp only [phaseFiberSplitEquiv]
  exact rt.xFiberEquiv_symm_fst W S R Z hSR hSZ hRZ hpart z α.1 β.1

lemma phaseFiberSplitEquiv_symm_xR
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (α : SideS (rt := rt) W D S) (β : SideC (rt := rt) W D S R) :
    (fun v : ↥R =>
      ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).1.1 v.1) =
      β.1 := by
  classical
  dsimp only [phaseFiberSplitEquiv]
  exact rt.xFiberEquiv_symm_snd W S R Z hSR hSZ hRZ hpart z α.1 β.1

lemma phaseFiberSplitEquiv_symm_xZ
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (α : SideS (rt := rt) W D S) (β : SideC (rt := rt) W D S R) :
    (fun v : ↥Z =>
      ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).1.1 v.1) =
      z :=
  ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).2

lemma phaseFiberSplitEquiv_symm_yS
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (α : SideS (rt := rt) W D S) (β : SideC (rt := rt) W D S R)
    (b : {b : rt.BlockIndex D // rt.blockInS D S b}) :
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).1.2 b.1 =
      α.2 b := by
  classical
  dsimp only [phaseFiberSplitEquiv]
  exact LeafCondition.piSplit_symm_apply_of
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → W)
    (fun b : rt.BlockIndex D => rt.blockInS D S b) α.2 β.2 b.1 b.2

lemma phaseFiberSplitEquiv_symm_yC
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (α : SideS (rt := rt) W D S) (β : SideC (rt := rt) W D S R)
    (b : {b : rt.BlockIndex D // ¬ rt.blockInS D S b}) :
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).1.2 b.1 =
      β.2 b := by
  classical
  dsimp only [phaseFiberSplitEquiv]
  exact LeafCondition.piSplit_symm_apply_not
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → W)
    (fun b : rt.BlockIndex D => rt.blockInS D S b) α.2 β.2 b.1 b.2

lemma phaseFiberSplitEquiv_xS
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (p : {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z}) :
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z p).1).1 =
      (fun v : ↥S => p.1.1 v.1) := by
  change ((rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z
    ⟨p.1.1, p.2⟩).1) = _
  exact rt.xFiberEquiv_apply_fst W S R Z hSR hSZ hRZ hpart z ⟨p.1.1, p.2⟩

lemma phaseFiberSplitEquiv_xR
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (p : {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z}) :
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z p).2).1 =
      (fun v : ↥R => p.1.1 v.1) := by
  change ((rt.xFiberEquiv (U := W) S R Z hSR hSZ hRZ hpart z
    ⟨p.1.1, p.2⟩).2) = _
  exact rt.xFiberEquiv_apply_snd W S R Z hSR hSZ hRZ hpart z ⟨p.1.1, p.2⟩

lemma phaseFiberSplitEquiv_yS
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (p : {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z}) :
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z p).1).2 =
      (fun b : {b : rt.BlockIndex D // rt.blockInS D S b} => p.1.2 b.1) := by
  change (LeafCondition.piSplit
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → W)
    (fun b : rt.BlockIndex D => rt.blockInS D S b) p.1.2).1 = _
  rfl

lemma phaseFiberSplitEquiv_yC
    (W : Type*) (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → W)
    (p : {p : BlockPhase (rt := rt) W D // (fun v : ↥Z => p.1 v.1) = z}) :
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z p).2).2 =
      (fun b : {b : rt.BlockIndex D // ¬ rt.blockInS D S b} => p.1.2 b.1) := by
  change (LeafCondition.piSplit
    (X := fun b : rt.BlockIndex D => ↥(rt.rootBlockIndex D b) → W)
    (fun b : rt.BlockIndex D => rt.blockInS D S b) p.1.2).2 = _
  rfl

noncomputable def phaseSideMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → U) :
    SideS (rt := rt) U D S → SideC (rt := rt) U D S R → ℝ :=
  fun α β => (rt.phaseLawBlock B hpos hE D K).mass
    ((rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z).symm (α, β)).1

lemma phaseSideMass_eq_inner
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → U)
    (α : SideS (rt := rt) U D S) (β : SideC (rt := rt) U D S R) :
    let e := rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z
    rt.phaseSideMass B hpos hE D K S R Z hSR hSZ hRZ hpart z α β =
      (rt.innerPhaseLaw B hpos hE D K).mass
        ((e.symm (α, β)).1.1,
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)).symm ((e.symm (α, β)).1.2)) := by
  classical
  let e := rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z
  unfold phaseSideMass
  change (rt.phaseLawBlock B hpos hE D K).mass (e.symm (α, β)).1 = _
  rw [rt.phaseLawBlock_mass B hpos hE D K (e.symm (α, β)).1.1 (e.symm (α, β)).1.2]

lemma rootProd_split
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U)
    (y : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (p : rt.BlockIndex D → Prop) [DecidablePred p] :
    (∏ b : rt.BlockIndex D, rt.blockMass B hpos D K x y b) =
      (∏ b ∈ Finset.univ.filter p, rt.blockMass B hpos D K x y b) *
      (∏ b ∈ Finset.univ.filter (fun b => ¬ p b),
        rt.blockMass B hpos D K x y b) := by
  exact (Finset.prod_filter_mul_prod_filter_not (Finset.univ) p
    (fun b => rt.blockMass B hpos D K x y b)).symm

noncomputable def sepS (U : Finset V) (A : Finset ↥rt.I) : Finset ↥rt.I :=
  rt.imageInI U ∪ A

noncomputable def sepZ (U : Finset V) (y : ↥rt.I) : Finset ↥rt.I :=
  Finset.univ.filter (fun v : ↥rt.I => v.1 ∈ rt.Bset U \ {y.1})

noncomputable def sepR (U : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I) :
    Finset ↥rt.I :=
  Finset.univ \ (rt.sepS U A ∪ rt.sepZ U y)

lemma image_sepS (D U : Finset V) (hU : U ∈ rt.components D)
    (A : Finset ↥rt.I) :
    (rt.sepS U A).image Subtype.val = U ∪ A.image Subtype.val := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    rw [sepS, Finset.mem_union] at hz
    rcases hz with hzU | hzA
    · exact Finset.mem_union_left _ (rt.mem_imageInI.mp hzU)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hzA, rfl⟩)
  · intro hv
    rcases Finset.mem_union.mp hv with hvU | hvA
    · apply Finset.mem_image.mpr
      refine ⟨⟨v, rt.component_subset_I hU hvU⟩, ?_, rfl⟩
      rw [sepS, Finset.mem_union]
      exact Or.inl (rt.mem_imageInI.mpr hvU)
    · rcases Finset.mem_image.mp hvA with ⟨a, ha, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨a, ?_, rfl⟩
      rw [sepS, Finset.mem_union]
      exact Or.inr ha

set_option maxHeartbeats 8000000 in
lemma blockInS_sepS_old (D U : Finset V) (hU : U ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (J : ↥(rt.components D)) :
    rt.blockInS D (rt.sepS U A) (Sum.inl J) ↔ J.1 = U := by
  classical
  change J.1 ⊆ (rt.sepS U A).image Subtype.val ↔ J.1 = U
  rw [rt.image_sepS D U hU A]
  constructor
  · intro hJin
    by_contra hne
    have hJU : Disjoint J.1 U := by
      rw [Finset.disjoint_left]
      intro v hvJ hvU
      exact hne (rt.component_eq_of_mem_inter J.2 hU hvJ hvU)
    have hJA : ∀ v ∈ J.1, v ∉ A.image Subtype.val := by
      intro v hvJ hvA
      have hvD : v ∈ D := hAD hvA
      have hvI : v ∈ rt.I \ D := rt.component_subset_I_sdiff J.2 hvJ
      exact (Finset.mem_sdiff.mp hvI).2 hvD
    have hJempty : J.1 = ∅ := by
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hvJ
      rcases Finset.mem_union.mp (hJin hvJ) with hvU | hvA
      · exact Finset.disjoint_left.mp hJU hvJ hvU
      · exact hJA v hvJ hvA
    rcases rt.component_nonempty J.2 with ⟨v, hvJ⟩
    rw [hJempty] at hvJ
    exact Finset.notMem_empty v hvJ
  · intro hJU
    rw [hJU]
    intro v hvU
    exact Finset.mem_union_left _ hvU

set_option maxHeartbeats 8000000 in
lemma blockInS_sepS_pending (D U : Finset V) (hU : U ∈ rt.components D)
    (A : Finset ↥rt.I) (r : ↥(rt.Rset D)) :
    rt.blockInS D (rt.sepS U A) (Sum.inr r) ↔
      rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈ A := by
  classical
  change (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈
    (rt.sepS U A).image Subtype.val ↔
      rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈ A
  rw [rt.image_sepS D U hU A]
  have hpD : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ D := by
    obtain ⟨hR, v, hvD, hvr⟩ := rt.mem_Rset.mp r.2
    have h' : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 = v := by
      symm
      exact (rt.exists_unique_root_nbr (rt.Rset_subset_R D r.2)).choose_spec.2
        v hvr.symm
    rw [h']
    exact hvD
  have hpU : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∉ U := by
    intro hpU
    have hpold : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ rt.I \ D :=
      rt.component_subset_I_sdiff hU hpU
    exact (Finset.mem_sdiff.mp hpold).2 hpD
  have hpA : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈ A ↔
      (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ A.image Subtype.val := by
    constructor
    · intro hp
      exact Finset.mem_image.mpr ⟨_, hp, rfl⟩
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, hap⟩
      have hae : a = rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ := Subtype.ext hap
      rw [← hae]
      exact ha
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hpU' | hpA'
    · exact (hpU hpU').elim
    · exact hpA.mpr hpA'
  · intro hp
    exact Finset.mem_union_right _ (hpA.mp hp)

lemma blockDist_inl_eq_of_agree
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (J : ↥(rt.components D)) (x x' : ↥rt.I → U)
    (hx : ∀ v : ↥J.1,
      x ⟨v.1, rt.component_subset_I J.2 v.2⟩ =
        x' ⟨v.1, rt.component_subset_I J.2 v.2⟩) :
    rt.blockDist B hpos D K x (Sum.inl J) =
      rt.blockDist B hpos D K x' (Sum.inl J) := by
  change (K J.1 (fun v : ↥J.1 =>
      x ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
        (rt.rootBlockFunEquiv (U := U) J.1).toFun =
    (K J.1 (fun v : ↥J.1 =>
      x' ⟨v.1, rt.component_subset_I J.2 v.2⟩)).map
        (rt.rootBlockFunEquiv (U := U) J.1).toFun
  have hxJ : (fun v : ↥J.1 =>
      x ⟨v.1, rt.component_subset_I J.2 v.2⟩) =
      (fun v : ↥J.1 =>
        x' ⟨v.1, rt.component_subset_I J.2 v.2⟩) := by
    funext v
    exact hx v
  rw [hxJ]

lemma blockDist_inr_eq_of_agree
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (r : ↥(rt.Rset D)) (x x' : ↥rt.I → U)
    (hx : x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩) =
      x' (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩)) :
    rt.blockDist B hpos D K x (Sum.inr r) =
      rt.blockDist B hpos D K x' (Sum.inr r) := by
  change (hostStep B hpos
      (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a) =
    (hostStep B hpos
      (x' (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).map
        (fun a => fun _ : ↥(rt.rootBlockIndex D (Sum.inr r)) => a)
  rw [hx]

lemma sepR_old_vertex
    (D U : Finset V) (hU : U ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (y : ↥rt.I) (J : ↥(rt.components D)) (hJne : J.1 ≠ U)
    {v : V} (hvJ : v ∈ J.1) :
    (⟨v, rt.component_subset_I J.2 hvJ⟩ : ↥rt.I) ∈ rt.sepR U A y := by
  classical
  rw [sepR, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_union]
  refine not_or.mpr ⟨?_, ?_⟩
  · intro hS
    rw [sepS, Finset.mem_union] at hS
    rcases hS with hU' | hA
    · rw [rt.mem_imageInI] at hU'
      exact hJne (rt.component_eq_of_mem_inter J.2 hU hvJ hU')
    · have hvA : v ∈ A.image Subtype.val :=
        Finset.mem_image.mpr ⟨⟨v, rt.component_subset_I J.2 hvJ⟩, hA, rfl⟩
      have hvD : v ∈ D := hAD hvA
      exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff J.2 hvJ)).2 hvD
  · intro hZ
    rw [sepZ, Finset.mem_filter] at hZ
    have hvB : v ∈ rt.Bset U := (Finset.mem_sdiff.mp hZ.2).1
    have hvD : v ∈ D := rt.component_Bset_subset_D hU hvB
    exact (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff J.2 hvJ)).2 hvD

set_option maxHeartbeats 10000000 in
lemma blockMass_inS_congr
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (x x' : ↥rt.I → U)
    (yf yf' : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (hxS : ∀ v : ↥rt.I, v ∈ rt.sepS Uset A → x v = x' v)
    (hy : ∀ b, rt.blockInS D (rt.sepS Uset A) b → yf b = yf' b)
    (b : rt.BlockIndex D) (hbS : rt.blockInS D (rt.sepS Uset A) b) :
    rt.blockMass B hpos D K x yf b =
      rt.blockMass B hpos D K x' yf' b := by
  classical
  cases b with
  | inl J =>
    have hxJ : ∀ v : ↥J.1,
        x ⟨v.1, rt.component_subset_I J.2 v.2⟩ =
          x' ⟨v.1, rt.component_subset_I J.2 v.2⟩ := by
      intro v
      have hvS : (⟨v.1, rt.component_subset_I J.2 v.2⟩ : ↥rt.I) ∈
          rt.sepS Uset A := by
        rcases Finset.mem_image.mp (hbS v.2) with ⟨z, hzS, hzv⟩
        have hzeq : z = ⟨v.1, rt.component_subset_I J.2 v.2⟩ := Subtype.ext hzv
        rw [← hzeq]
        exact hzS
      exact hxS _ hvS
    have hbd := rt.blockDist_inl_eq_of_agree B hpos D K J x x' hxJ
    unfold blockMass
    rw [hbd, hy (Sum.inl J) hbS]
  | inr r =>
    have hpA : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈ A :=
      (rt.blockInS_sepS_pending D Uset hUset A r).mp hbS
    have hpS : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈ rt.sepS Uset A :=
      Finset.mem_union_right _ hpA
    have hbd := rt.blockDist_inr_eq_of_agree B hpos D K r x x' (hxS _ hpS)
    unfold blockMass
    rw [hbd, hy (Sum.inr r) hbS]

set_option maxHeartbeats 10000000 in
lemma blockMass_notInS_congr
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (y : ↥rt.I)
    (x x' : ↥rt.I → U)
    (yf yf' : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (hxR : ∀ v : ↥rt.I,
      v ∈ rt.sepR Uset A y ∪ rt.sepZ Uset y → x v = x' v)
    (hy : ∀ b, ¬ rt.blockInS D (rt.sepS Uset A) b → yf b = yf' b)
    (b : rt.BlockIndex D) (hbS : ¬ rt.blockInS D (rt.sepS Uset A) b) :
    rt.blockMass B hpos D K x yf b =
      rt.blockMass B hpos D K x' yf' b := by
  classical
  cases b with
  | inl J =>
    have hJne : J.1 ≠ Uset := by
      intro hJU
      apply hbS
      rw [rt.blockInS_sepS_old D Uset hUset A hAD J]
      exact hJU
    have hxJ : ∀ v : ↥J.1,
        x ⟨v.1, rt.component_subset_I J.2 v.2⟩ =
          x' ⟨v.1, rt.component_subset_I J.2 v.2⟩ := by
      intro v
      have hvR : (⟨v.1, rt.component_subset_I J.2 v.2⟩ : ↥rt.I) ∈
          rt.sepR Uset A y := rt.sepR_old_vertex D Uset hUset A hAD y J hJne v.2
      exact hxR _ (Finset.mem_union_left _ hvR)
    have hbd := rt.blockDist_inl_eq_of_agree B hpos D K J x x' hxJ
    unfold blockMass
    rw [hbd, hy (Sum.inl J) hbS]
  | inr r =>
    have hpNotA : ¬ rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈ A := by
      intro hpA
      apply hbS
      exact (rt.blockInS_sepS_pending D Uset hUset A r).mpr hpA
    have hpD : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ D := by
      obtain ⟨hR, v, hvD, hvr⟩ := rt.mem_Rset.mp r.2
      have h' : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 = v := by
        symm
        exact (rt.exists_unique_root_nbr (rt.Rset_subset_R D r.2)).choose_spec.2
          v hvr.symm
      rw [h']
      exact hvD
    have hpNotS : ¬ rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈
        rt.sepS Uset A := by
      intro hpS
      rw [sepS, Finset.mem_union] at hpS
      rcases hpS with hpU | hpA'
      · rw [rt.mem_imageInI] at hpU
        have hpold : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈
            rt.I \ D := rt.component_subset_I_sdiff hUset hpU
        exact (Finset.mem_sdiff.mp hpold).2 hpD
      · exact hpNotA hpA'
    have hpRZ : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈
        rt.sepR Uset A y ∪ rt.sepZ Uset y := by
      by_cases hpZ : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈
          rt.sepZ Uset y
      · exact Finset.mem_union_right _ hpZ
      · have hpR : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ ∈
            rt.sepR Uset A y := by
          rw [sepR, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_union]
          exact not_or.mpr ⟨hpNotS, hpZ⟩
        exact Finset.mem_union_left _ hpR
    have hbd := rt.blockDist_inr_eq_of_agree B hpos D K r x x'
      (hxR _ hpRZ)
    unfold blockMass
    rw [hbd, hy (Sum.inr r) hbS]

noncomputable def sepWeightProd (B : BipartiteHost U) (x : ↥rt.I → U)
    (S : Finset ↥rt.I) : ℝ :=
  ∏ v ∈ S,
    (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))

noncomputable def sepSGood (B : BipartiteHost U) (Uset : Finset V)
    (A : Finset ↥rt.I) (y : ↥rt.I) (x : ↥rt.I → U) : Prop :=
  IsClassHom ((innerGraph rt).induce
      (↑(rt.sepS Uset A ∪ rt.sepZ Uset y) : Set ↥rt.I))
    (fun v : ↥(↑(rt.sepS Uset A ∪ rt.sepZ Uset y) : Set ↥rt.I) =>
      rt.colour v.1.1) B
    (fun v : ↥(↑(rt.sepS Uset A ∪ rt.sepZ Uset y) : Set ↥rt.I) => x v.1)

noncomputable def sepRGood (B : BipartiteHost U) (Uset : Finset V)
    (A : Finset ↥rt.I) (y : ↥rt.I) (x : ↥rt.I → U) : Prop :=
  IsClassHom ((innerGraph rt).induce
      (↑(rt.sepR Uset A y ∪ rt.sepZ Uset y) : Set ↥rt.I))
    (fun v : ↥(↑(rt.sepR Uset A y ∪ rt.sepZ Uset y) : Set ↥rt.I) =>
      rt.colour v.1.1) B
    (fun v : ↥(↑(rt.sepR Uset A y ∪ rt.sepZ Uset y) : Set ↥rt.I) => x v.1)

noncomputable def sepInSProd (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (A : Finset ↥rt.I)
    (x : ↥rt.I → U)
    (yf : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) : ℝ :=
  ∏ b ∈ Finset.univ.filter (rt.blockInS D (rt.sepS Uset A)),
    rt.blockMass B hpos D K x yf b

noncomputable def sepNotSProd (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (A : Finset ↥rt.I)
    (x : ↥rt.I → U)
    (yf : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) : ℝ :=
  ∏ b ∈ Finset.univ.filter (fun b => ¬ rt.blockInS D (rt.sepS Uset A) b),
    rt.blockMass B hpos D K x yf b

noncomputable def sepFS (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (x : ↥rt.I → U)
    (yf : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) : ℝ :=
  (if rt.sepSGood B Uset A y x then rt.sepWeightProd B x (rt.sepS Uset A) else 0) *
    rt.sepInSProd B hpos D K Uset A x yf

noncomputable def sepFC (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (x : ↥rt.I → U)
    (yf : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) : ℝ :=
  (if rt.sepRGood B Uset A y x then rt.sepWeightProd B x (rt.sepR Uset A y) else 0) *
    (rt.sepWeightProd B x (rt.sepZ Uset y) / (ecard B.G : ℝ)) *
    rt.sepNotSProd B hpos D K Uset A x yf

set_option maxHeartbeats 8000000 in
lemma separator_partition
    (D U : Finset V) (hU : U ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ U)
    (hBA : ∀ z (hz : z ∈ rt.Bset U), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I U hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) :
    let S := rt.sepS U A
    let Z := rt.sepZ U y
    let R := rt.sepR U A y
    S ∪ R ∪ Z = Finset.univ ∧
    Disjoint S R ∧ Disjoint R Z ∧ Disjoint S Z ∧
    (∀ a ∈ S, ∀ b ∈ R, ¬ (innerGraph rt).Adj a b) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.ext
    intro v
    simp only [Finset.mem_univ, iff_true]
    by_cases hvS : v ∈ rt.sepS U A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvS)
    · by_cases hvZ : v ∈ rt.sepZ U y
      · exact Finset.mem_union_right _ hvZ
      · have hvR : v ∈ rt.sepR U A y := by
          rw [sepR, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ v, ?_⟩
          simp only [Finset.mem_union]
          exact not_or.mpr ⟨hvS, hvZ⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hvR)
  · rw [Finset.disjoint_left]
    intro v hvS hvR
    rw [sepR, Finset.mem_sdiff] at hvR
    exact hvR.2 (Finset.mem_union_left _ hvS)
  · rw [Finset.disjoint_left]
    intro v hvR hvZ
    rw [sepR, Finset.mem_sdiff] at hvR
    exact hvR.2 (Finset.mem_union_right _ hvZ)
  · rw [Finset.disjoint_left]
    intro v hvS hvZ
    rw [sepS, Finset.mem_union] at hvS
    rw [sepZ, Finset.mem_filter] at hvZ
    have hvB : v.1 ∈ rt.Bset U := by
      exact (Finset.mem_sdiff.mp hvZ.2).1
    have hvne : v.1 ≠ y.1 := by
      simpa using (Finset.mem_sdiff.mp hvZ.2).2
    rcases hvS with hvU | hvA
    · rw [rt.mem_imageInI] at hvU
      have hvUold : v.1 ∈ rt.I \ D := rt.component_subset_I_sdiff hU hvU
      have hvD : v.1 ∈ D := rt.component_Bset_subset_D hU hvB
      exact (Finset.mem_sdiff.mp hvUold).2 hvD
    · have hnot := hBA v.1 hvB hvne
      have hveq : (⟨v.1, rt.Bset_subset_I U hvB⟩ : ↥rt.I) = v := Subtype.ext rfl
      rw [hveq] at hnot
      exact hnot hvA
  · intro a haS b hbR hAdj
    rw [sepR, Finset.mem_sdiff] at hbR
    have hbS : b ∉ rt.sepS U A := fun h => hbR.2 (Finset.mem_union_left _ h)
    have hbZ : b ∉ rt.sepZ U y := fun h => hbR.2 (Finset.mem_union_right _ h)
    rw [sepS, Finset.mem_union] at haS
    rcases haS with haU | haA
    · rw [rt.mem_imageInI] at haU
      have hbU : b.1 ∉ U := by
        intro hbU
        apply hbS
        exact Finset.mem_union_left _ (by rw [rt.mem_imageInI]; exact hbU)
      have hbB : b.1 ∈ rt.Bset U := by
        rw [rt.mem_Bset]
        exact ⟨b.2, hbU, a.1, haU, show rt.G.Adj a.1 b.1 from hAdj⟩
      have hbne : b.1 ≠ y.1 := by
        intro hby
        have hbyA : b ∈ A := by
          have hbeq : b = y := Subtype.ext hby
          rw [hbeq]
          exact hyA
        exact hbS (Finset.mem_union_right _ hbyA)
      have hbZ' : b ∈ rt.sepZ U y := by
        rw [sepZ, Finset.mem_filter]
        refine ⟨Finset.mem_univ b, ?_⟩
        rw [Finset.mem_sdiff]
        exact ⟨hbB, by simpa using hbne⟩
      exact hbZ hbZ'
    · have hbne_u : b ≠ u := by
        intro hbu
        have huS : u ∈ rt.sepS U A := by
          rw [sepS, Finset.mem_union]
          exact Or.inl (by rw [rt.mem_imageInI]; exact huU)
        rw [hbu] at hbS
        exact hbS huS
      have hb_notA : b ∉ A := fun hbA => hbS (Finset.mem_union_right _ hbA)
      have hb_notinsert : b ∈ Finset.univ \ (insert u A : Finset ↥rt.I) := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ b, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hbne_u, hb_notA⟩
      exact hnoCross a haA b hb_notinsert hAdj

set_option maxHeartbeats 30000000 in
lemma separator_phaseLaw_factor
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (x : ↥rt.I → U)
    (yfun : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :
    let SI := rt.sepS Uset A
    let ZI := rt.sepZ Uset y
    let RI := rt.sepR Uset A y
    let pS := rt.blockInS D SI
    let SGood := IsClassHom ((innerGraph rt).induce (↑(SI ∪ ZI) : Set ↥rt.I))
      (fun v : ↥(↑(SI ∪ ZI) : Set ↥rt.I) => rt.colour v.1.1) B
      (fun v : ↥(↑(SI ∪ ZI) : Set ↥rt.I) => x v.1)
    let RGood := IsClassHom ((innerGraph rt).induce (↑(RI ∪ ZI) : Set ↥rt.I))
      (fun v : ↥(↑(RI ∪ ZI) : Set ↥rt.I) => rt.colour v.1.1) B
      (fun v : ↥(↑(RI ∪ ZI) : Set ↥rt.I) => x v.1)
    let wS := ∏ v ∈ SI,
      (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
    let wR := ∏ v ∈ RI,
      (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
    let wZ := ∏ v ∈ ZI,
      (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
    let inSProd := ∏ b ∈ Finset.univ.filter pS,
      rt.blockMass B hpos D K x yfun b
    let notSProd := ∏ b ∈ Finset.univ.filter (fun b => ¬ pS b),
      rt.blockMass B hpos D K x yfun b
    let FS := (if SGood then wS else 0) * inSProd
    let FC := (if RGood then wR else 0) * (wZ / (ecard B.G : ℝ)) * notSProd
    (rt.innerPhaseLaw B hpos hE D K).mass
      (x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yfun) = FS * FC := by
  classical
  let SI := rt.sepS Uset A
  let ZI := rt.sepZ Uset y
  let RI := rt.sepR Uset A y
  let pS := rt.blockInS D SI
  let SGood := IsClassHom ((innerGraph rt).induce (↑(SI ∪ ZI) : Set ↥rt.I))
    (fun v : ↥(↑(SI ∪ ZI) : Set ↥rt.I) => rt.colour v.1.1) B
    (fun v : ↥(↑(SI ∪ ZI) : Set ↥rt.I) => x v.1)
  let RGood := IsClassHom ((innerGraph rt).induce (↑(RI ∪ ZI) : Set ↥rt.I))
    (fun v : ↥(↑(RI ∪ ZI) : Set ↥rt.I) => rt.colour v.1.1) B
    (fun v : ↥(↑(RI ∪ ZI) : Set ↥rt.I) => x v.1)
  let wS := ∏ v ∈ SI,
    (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
  let wR := ∏ v ∈ RI,
    (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
  let wZ := ∏ v ∈ ZI,
    (LeafCondition.deg B.G (x v) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) v : ℤ))
  let inSProd := ∏ b ∈ Finset.univ.filter pS,
    rt.blockMass B hpos D K x yfun b
  let notSProd := ∏ b ∈ Finset.univ.filter (fun b => ¬ pS b),
    rt.blockMass B hpos D K x yfun b
  let FS := (if SGood then wS else 0) * inSProd
  let FC := (if RGood then wR else 0) * (wZ / (ecard B.G : ℝ)) * notSProd
  change (rt.innerPhaseLaw B hpos hE D K).mass
      (x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yfun) = FS * FC
  have hparts := rt.separator_partition D Uset hUset A y u hyA huU hBA hnoCross
  dsimp only at hparts
  obtain ⟨hpart, hdisjSR, hdisjRZ, hdisjSZ, hnoSR⟩ := hparts
  have hInner := rt.innerMass_partition B SI RI ZI hpart hdisjSR hdisjSZ hdisjRZ hnoSR x
  have hPhase := rt.innerPhaseLaw_mass_blocks B hpos hE D K x yfun
  have hLaw : (rt.innerLaw B hpos hE).mass x =
      treeHomMass (innerGraph rt) (fun v : ↥rt.I => rt.colour v.1) B x /
        (ecard B.G : ℝ) := rfl
  have hRoot := rt.rootProd_split B hpos D K x yfun pS
  rw [hPhase, hRoot, hLaw, hInner]
  dsimp only [FS, FC, wS, wR, wZ, inSProd, notSProd]
  ring

set_option maxHeartbeats 30000000 in
lemma separator_phaseLaw_factor_global
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (x : ↥rt.I → U)
    (yfun : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) :
    (rt.innerPhaseLaw B hpos hE D K).mass
      (x, (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)).symm yfun) =
      rt.sepFS B hpos D K Uset A y x yfun *
        rt.sepFC B hpos D K Uset A y x yfun := by
  have h := rt.separator_phaseLaw_factor B hpos hE K D Uset hUset A y u hyA huU hBA
    hnoCross x yfun
  dsimp only [sepFS, sepFC, sepSGood, sepRGood, sepWeightProd, sepInSProd,
    sepNotSProd] at h ⊢
  exact h

set_option maxHeartbeats 10000000 in
lemma sepFS_congr
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (x x' : ↥rt.I → U)
    (yf yf' : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (hx : ∀ v : ↥rt.I, v ∈ rt.sepS Uset A ∪ rt.sepZ Uset y → x v = x' v)
    (hy : ∀ b, rt.blockInS D (rt.sepS Uset A) b → yf b = yf' b) :
    rt.sepFS B hpos D K Uset A y x yf =
      rt.sepFS B hpos D K Uset A y x' yf' := by
  classical
  have hxres : (fun v : ↥(↑(rt.sepS Uset A ∪ rt.sepZ Uset y) : Set ↥rt.I) =>
        x v.1) =
      (fun v : ↥(↑(rt.sepS Uset A ∪ rt.sepZ Uset y) : Set ↥rt.I) => x' v.1) := by
    funext v
    exact hx v.1 (by simpa using v.2)
  have hSGood : rt.sepSGood B Uset A y x ↔ rt.sepSGood B Uset A y x' := by
    unfold sepSGood
    rw [hxres]
  have hW : rt.sepWeightProd B x (rt.sepS Uset A) =
      rt.sepWeightProd B x' (rt.sepS Uset A) := by
    unfold sepWeightProd
    apply Finset.prod_congr rfl
    intro v hv
    rw [hx v (Finset.mem_union_left _ hv)]
  have hProd : rt.sepInSProd B hpos D K Uset A x yf =
      rt.sepInSProd B hpos D K Uset A x' yf' := by
    unfold sepInSProd
    apply Finset.prod_congr rfl
    intro b hb
    have hbS : rt.blockInS D (rt.sepS Uset A) b :=
      (Finset.mem_filter.mp hb).2
    exact rt.blockMass_inS_congr B hpos D K Uset hUset A y x x' yf yf'
      (fun v hv => hx v (Finset.mem_union_left _ hv)) hy b hbS
  unfold sepFS
  by_cases h : rt.sepSGood B Uset A y x
  · have h' : rt.sepSGood B Uset A y x' := hSGood.mp h
    simp only [h, h', if_true, hW, hProd]
  · have h' : ¬ rt.sepSGood B Uset A y x' := fun hh => h (hSGood.mpr hh)
    simp only [h, h', if_false, hProd]

set_option maxHeartbeats 10000000 in
lemma sepFC_congr
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (y : ↥rt.I)
    (x x' : ↥rt.I → U)
    (yf yf' : ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U)
    (hx : ∀ v : ↥rt.I,
      v ∈ rt.sepR Uset A y ∪ rt.sepZ Uset y → x v = x' v)
    (hy : ∀ b, ¬ rt.blockInS D (rt.sepS Uset A) b → yf b = yf' b) :
    rt.sepFC B hpos D K Uset A y x yf =
      rt.sepFC B hpos D K Uset A y x' yf' := by
  classical
  have hxres : (fun v : ↥(↑(rt.sepR Uset A y ∪ rt.sepZ Uset y) : Set ↥rt.I) =>
        x v.1) =
      (fun v : ↥(↑(rt.sepR Uset A y ∪ rt.sepZ Uset y) : Set ↥rt.I) =>
        x' v.1) := by
    funext v
    exact hx v.1 (by simpa using v.2)
  have hRGood : rt.sepRGood B Uset A y x ↔ rt.sepRGood B Uset A y x' := by
    unfold sepRGood
    rw [hxres]
  have hWR : rt.sepWeightProd B x (rt.sepR Uset A y) =
      rt.sepWeightProd B x' (rt.sepR Uset A y) := by
    unfold sepWeightProd
    apply Finset.prod_congr rfl
    intro v hv
    rw [hx v (Finset.mem_union_left _ hv)]
  have hWZ : rt.sepWeightProd B x (rt.sepZ Uset y) =
      rt.sepWeightProd B x' (rt.sepZ Uset y) := by
    unfold sepWeightProd
    apply Finset.prod_congr rfl
    intro v hv
    rw [hx v (Finset.mem_union_right _ hv)]
  have hProd : rt.sepNotSProd B hpos D K Uset A x yf =
      rt.sepNotSProd B hpos D K Uset A x' yf' := by
    unfold sepNotSProd
    apply Finset.prod_congr rfl
    intro b hb
    have hbS : ¬ rt.blockInS D (rt.sepS Uset A) b :=
      (Finset.mem_filter.mp hb).2
    exact rt.blockMass_notInS_congr B hpos D K Uset hUset A hAD y x x' yf yf'
      hx hy b hbS
  unfold sepFC
  by_cases h : rt.sepRGood B Uset A y x
  · have h' : rt.sepRGood B Uset A y x' := hRGood.mp h
    simp only [h, h', if_true, hWR, hWZ, hProd]
  · have h' : ¬ rt.sepRGood B Uset A y x' := fun hh => h (hRGood.mpr hh)
    simp only [h, h', if_false, hWZ, hProd]

set_option maxHeartbeats 20000000 in
lemma separator_FS_eq_same_alpha
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (α : SideS (rt := rt) U D (rt.sepS Uset A))
    (β β' : SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y)) :
    let e := rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
    rt.sepFS B hpos D K Uset A y
        ((e.symm (α, β)).1.1) ((e.symm (α, β)).1.2) =
      rt.sepFS B hpos D K Uset A y
        ((e.symm (α, β')).1.1) ((e.symm (α, β')).1.2) := by
  classical
  let S := rt.sepS Uset A
  let R := rt.sepR Uset A y
  let Z := rt.sepZ Uset y
  let e := rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z
  have hx : ∀ v : ↥rt.I, v ∈ S ∪ Z →
      ((e.symm (α, β)).1.1) v = ((e.symm (α, β')).1.1) v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvS | hvZ
    · have hp := congrFun (rt.phaseFiberSplitEquiv_symm_xS U D S R Z hSR hSZ hRZ hpart z α β)
        ⟨v, hvS⟩
      have hq := congrFun (rt.phaseFiberSplitEquiv_symm_xS U D S R Z hSR hSZ hRZ hpart z α β')
        ⟨v, hvS⟩
      simpa [S, R, Z, e] using hp.trans hq.symm
    · have hp := congrFun
        (rt.phaseFiberSplitEquiv_symm_xZ U D S R Z hSR hSZ hRZ hpart z α β) ⟨v, hvZ⟩
      have hq := congrFun
        (rt.phaseFiberSplitEquiv_symm_xZ U D S R Z hSR hSZ hRZ hpart z α β') ⟨v, hvZ⟩
      simpa [S, R, Z, e] using hp.trans hq.symm
  have hy : ∀ b, rt.blockInS D S b →
      ((e.symm (α, β)).1.2) b = ((e.symm (α, β')).1.2) b := by
    intro b hb
    have hp := rt.phaseFiberSplitEquiv_symm_yS U D S R Z hSR hSZ hRZ hpart z
      α β ⟨b, hb⟩
    have hq := rt.phaseFiberSplitEquiv_symm_yS U D S R Z hSR hSZ hRZ hpart z
      α β' ⟨b, hb⟩
    have hp' : ((e.symm (α, β)).1.2) b = α.2 ⟨b, hb⟩ := by
      simpa [S, R, Z, e] using hp
    have hq' : ((e.symm (α, β')).1.2) b = α.2 ⟨b, hb⟩ := by
      simpa [S, R, Z, e] using hq
    exact hp'.trans hq'.symm
  exact rt.sepFS_congr B hpos D K Uset hUset A y
    ((e.symm (α, β)).1.1) ((e.symm (α, β')).1.1)
    ((e.symm (α, β)).1.2) ((e.symm (α, β')).1.2) hx hy

set_option maxHeartbeats 20000000 in
lemma separator_FC_eq_same_beta
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (y : ↥rt.I)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (α α' : SideS (rt := rt) U D (rt.sepS Uset A))
    (β : SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y)) :
    let e := rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
    rt.sepFC B hpos D K Uset A y
        ((e.symm (α, β)).1.1) ((e.symm (α, β)).1.2) =
      rt.sepFC B hpos D K Uset A y
        ((e.symm (α', β)).1.1) ((e.symm (α', β)).1.2) := by
  classical
  let S := rt.sepS Uset A
  let R := rt.sepR Uset A y
  let Z := rt.sepZ Uset y
  let e := rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z
  have hx : ∀ v : ↥rt.I, v ∈ R ∪ Z →
      ((e.symm (α, β)).1.1) v = ((e.symm (α', β)).1.1) v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvR | hvZ
    · have hp := congrFun (rt.phaseFiberSplitEquiv_symm_xR U D S R Z hSR hSZ hRZ hpart z α β)
        ⟨v, hvR⟩
      have hq := congrFun (rt.phaseFiberSplitEquiv_symm_xR U D S R Z hSR hSZ hRZ hpart z α' β)
        ⟨v, hvR⟩
      simpa [S, R, Z, e] using hp.trans hq.symm
    · have hp := congrFun
        (rt.phaseFiberSplitEquiv_symm_xZ U D S R Z hSR hSZ hRZ hpart z α β) ⟨v, hvZ⟩
      have hq := congrFun
        (rt.phaseFiberSplitEquiv_symm_xZ U D S R Z hSR hSZ hRZ hpart z α' β) ⟨v, hvZ⟩
      simpa [S, R, Z, e] using hp.trans hq.symm
  have hy : ∀ b, ¬ rt.blockInS D S b →
      ((e.symm (α, β)).1.2) b = ((e.symm (α', β)).1.2) b := by
    intro b hb
    have hp := rt.phaseFiberSplitEquiv_symm_yC U D S R Z hSR hSZ hRZ hpart z
      α β ⟨b, hb⟩
    have hq := rt.phaseFiberSplitEquiv_symm_yC U D S R Z hSR hSZ hRZ hpart z
      α' β ⟨b, hb⟩
    have hp' : ((e.symm (α, β)).1.2) b = β.2 ⟨b, hb⟩ := by
      simpa [S, R, Z, e] using hp
    have hq' : ((e.symm (α', β)).1.2) b = β.2 ⟨b, hb⟩ := by
      simpa [S, R, Z, e] using hq
    exact hp'.trans hq'.symm
  exact rt.sepFC_congr B hpos D K Uset hUset A hAD y
    ((e.symm (α, β)).1.1) ((e.symm (α', β)).1.1)
    ((e.symm (α, β)).1.2) ((e.symm (α', β)).1.2) hx hy


set_option maxHeartbeats 30000000 in
lemma phaseSideMass_eq_factor
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (α : SideS (rt := rt) U D (rt.sepS Uset A))
    (β : SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y)) :
    let e := rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
    rt.phaseSideMass B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z α β =
      rt.sepFS B hpos D K Uset A y
          ((e.symm (α, β)).1.1) ((e.symm (α, β)).1.2) *
        rt.sepFC B hpos D K Uset A y
          ((e.symm (α, β)).1.1) ((e.symm (α, β)).1.2) := by
  classical
  dsimp only
  let e := rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
    (rt.sepZ Uset y) hSR hSZ hRZ hpart z
  have h := rt.phaseSideMass_eq_inner B hpos hE D K (rt.sepS Uset A)
    (rt.sepR Uset A y) (rt.sepZ Uset y) hSR hSZ hRZ hpart z α β
  dsimp only at h
  rw [h]
  exact rt.separator_phaseLaw_factor_global B hpos hE K D Uset hUset A y u hyA huU hBA
    hnoCross ((e.symm (α, β)).1.1) ((e.symm (α, β)).1.2)

set_option maxHeartbeats 40000000 in
theorem separator_side_rectangle
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hAD : A.image Subtype.val ⊆ D)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (α α' : SideS (rt := rt) U D (rt.sepS Uset A))
    (β β' : SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y)) :
    rt.phaseSideMass B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z α β *
      rt.phaseSideMass B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z α' β' =
    rt.phaseSideMass B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z α β' *
      rt.phaseSideMass B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z α' β := by
  classical
  rw [rt.phaseSideMass_eq_factor B hpos hE D K Uset hUset A y u hyA huU hBA
        hnoCross hSR hSZ hRZ hpart z α β,
      rt.phaseSideMass_eq_factor B hpos hE D K Uset hUset A y u hyA huU hBA
        hnoCross hSR hSZ hRZ hpart z α' β',
      rt.phaseSideMass_eq_factor B hpos hE D K Uset hUset A y u hyA huU hBA
        hnoCross hSR hSZ hRZ hpart z α β',
      rt.phaseSideMass_eq_factor B hpos hE D K Uset hUset A y u hyA huU hBA
        hnoCross hSR hSZ hRZ hpart z α' β]
  have hFS1 := rt.separator_FS_eq_same_alpha B hpos D K Uset hUset A y hSR hSZ
    hRZ hpart z α β β'
  have hFS2 := rt.separator_FS_eq_same_alpha B hpos D K Uset hUset A y hSR hSZ
    hRZ hpart z α' β' β
  have hFC1 := rt.separator_FC_eq_same_beta B hpos D K Uset hUset A hAD y hSR
    hSZ hRZ hpart z α α' β
  have hFC2 := rt.separator_FC_eq_same_beta B hpos D K Uset hUset A hAD y hSR
    hSZ hRZ hpart z α' α β'
  dsimp only at hFS1 hFS2 hFC1 hFC2
  rw [hFS1, hFS2, hFC1, hFC2]
  ring

noncomputable def blockU (D : Finset V) (Uset : Finset V)
    (hUset : Uset ∈ rt.components D) : rt.BlockIndex D :=
  Sum.inl ⟨Uset, hUset⟩

noncomputable def O0X (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I) : Finset V :=
  (D \ (A.image Subtype.val)) \ (rt.Bset Uset \ {y.1})

noncomputable def O0Root (A : Finset ↥rt.I) (Uset : Finset V) : Finset V :=
  rt.Rset (rt.I \ (A.image Subtype.val)) \ rt.Rset Uset

noncomputable def zToB (Uset : Finset V) (y : ↥rt.I)
    (z : ↥(rt.sepZ Uset y) → U) :
    ↥(rt.Bset Uset \ {y.1}) → U :=
  fun b => z ⟨⟨b.1, rt.Bset_subset_I Uset (Finset.mem_sdiff.mp b.2).1⟩, by
    rw [sepZ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, b.2⟩⟩

noncomputable def zOfB (Uset : Finset V) (y : ↥rt.I)
    (z : ↥(rt.Bset Uset \ {y.1}) → U) :
    ↥(rt.sepZ Uset y) → U :=
  fun v => z ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩

lemma zOfB_zToB (Uset : Finset V) (y : ↥rt.I)
    (z : ↥(rt.sepZ Uset y) → U) :
    rt.zOfB Uset y (rt.zToB Uset y z) = z := by
  funext v
  rfl

lemma zToB_zOfB (Uset : Finset V) (y : ↥rt.I)
    (z : ↥(rt.Bset Uset \ {y.1}) → U) :
    rt.zToB Uset y (rt.zOfB Uset y z) = z := by
  funext b
  rfl

lemma zOnB_eq_zToB_iff (Uset : Finset V) (y : ↥rt.I)
    (z : ↥(rt.sepZ Uset y) → U) (x : ↥rt.I → U) :
    rt.zOnB Uset y.1 x = rt.zToB Uset y z ↔
      (fun v : ↥(rt.sepZ Uset y) => x v.1) = z := by
  constructor
  · intro h
    funext v
    have hb := congrFun h ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩
    simpa [zOnB, zToB] using hb
  · intro h
    funext b
    have hv := congrFun h ⟨⟨b.1, rt.Bset_subset_I Uset (Finset.mem_sdiff.mp b.2).1⟩, by
      rw [sepZ, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, b.2⟩⟩
    simpa [zOnB, zToB] using hv

lemma O0X_to_R (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    {v : V} (hv : v ∈ rt.O0X D Uset A y) :
    (⟨v, hDI (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1⟩ : ↥rt.I) ∈
      rt.sepR Uset A y := by
  classical
  have h1 := Finset.mem_sdiff.mp hv
  have h2 := Finset.mem_sdiff.mp h1.1
  have hvD : v ∈ D := h2.1
  have hvA : v ∉ A.image Subtype.val := h2.2
  have hvZ : v ∉ rt.Bset Uset \ {y.1} := h1.2
  let vI : ↥rt.I := ⟨v, hDI hvD⟩
  change vI ∈ rt.sepR Uset A y
  have hnotS : vI ∉ rt.sepS Uset A := by
    rw [sepS, Finset.mem_union]
    intro h
    rcases h with hU | hA
    · rw [rt.mem_imageInI] at hU
      have hvOld : v ∈ rt.I \ D := rt.component_subset_I_sdiff hUset hU
      exact (Finset.mem_sdiff.mp hvOld).2 hvD
    · have hAmem : v ∈ A.image Subtype.val :=
        Finset.mem_image.mpr ⟨vI, hA, rfl⟩
      exact hvA hAmem
  have hnotZ : vI ∉ rt.sepZ Uset y := by
    rw [sepZ, Finset.mem_filter]
    intro hZ
    exact hvZ hZ.2
  rw [sepR, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_union]
  exact not_or.mpr ⟨hnotS, hnotZ⟩

noncomputable def O0XtoR (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (v : ↥(rt.O0X D Uset A y)) : ↥(rt.sepR Uset A y) :=
  let hvD : v.1 ∈ D := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp v.2).1).1
  ⟨⟨v.1, hDI hvD⟩, rt.O0X_to_R D Uset A y hUset hDI v.2⟩

set_option maxHeartbeats 20000000 in
lemma rootBlock_subset_O0Root
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (b : rt.BlockIndex D)
    (hbS : ¬ rt.blockInS D (rt.sepS Uset A) b) :
    ∀ r ∈ rt.rootBlockIndex D b, r.1 ∈ rt.O0Root A Uset := by
  classical
  intro r hr
  cases b with
  | inl J =>
    have hJne : J.1 ≠ Uset := by
      intro hJU
      apply hbS
      rw [rt.blockInS_sepS_old D Uset hUset A hAD J]
      exact hJU
    have hrJ : r.1 ∈ rt.Rset J.1 := by
      rw [rt.mem_rootBlock] at hr
      exact hr
    have hsub : J.1 ⊆ (rt.I \ (A.image Subtype.val)) := by
      intro v hvJ
      have hvI : v ∈ rt.I \ D := rt.component_subset_I_sdiff J.2 hvJ
      rw [Finset.mem_sdiff]
      refine ⟨(Finset.mem_sdiff.mp hvI).1, ?_⟩
      intro hvA
      exact (Finset.mem_sdiff.mp hvI).2 (hAD hvA)
    have hrI : r.1 ∈ rt.Rset (rt.I \ (A.image Subtype.val)) :=
      rt.Rset_mono hsub hrJ
    have hrU : r.1 ∉ rt.Rset Uset := by
      intro hrU
      have hdisj := rt.Rset_disjoint_of_components J.2 hUset hJne
      exact (Finset.disjoint_left.mp hdisj) hrJ hrU
    rw [O0Root, Finset.mem_sdiff]
    exact ⟨hrI, hrU⟩
  | inr r0 =>
    let p : ↥rt.I := rt.rootParent ⟨r0.1, rt.Rset_subset_R D r0.2⟩
    have hreq : r = ⟨r0.1, rt.Rset_subset_R D r0.2⟩ :=
      (rt.mem_rootBlockIndex_inr D r0 r).mp hr
    have hpNotA : p ∉ A := by
      intro hpA
      exact hbS ((rt.blockInS_sepS_pending D Uset hUset A r0).mpr hpA)
    have hpD : p.1 ∈ D := rt.rootParent_mem_of_mem_Rset (D := D) r0.2
    have hpI : p.1 ∈ rt.I := hDI hpD
    have hpNotU : p.1 ∉ Uset := by
      intro hpU
      have hpOld : p.1 ∈ rt.I \ D := rt.component_subset_I_sdiff hUset hpU
      exact (Finset.mem_sdiff.mp hpOld).2 hpD
    have hrI : r.1 ∈ rt.Rset (rt.I \ (A.image Subtype.val)) := by
      rw [rt.mem_Rset_iff_rootParent_mem]
      rw [hreq]
      rw [Finset.mem_sdiff]
      refine ⟨hpI, ?_⟩
      intro hpAimg
      rcases Finset.mem_image.mp hpAimg with ⟨a, ha, hap⟩
      have hae : a = p := Subtype.ext hap
      exact hpNotA (by rw [← hae]; exact ha)
    have hrU : r.1 ∉ rt.Rset Uset := by
      intro hrU
      have hpU : (rt.rootParent r).1 ∈ Uset :=
        (rt.mem_Rset_iff_rootParent_mem Uset r).mp hrU
      rw [hreq] at hpU
      exact hpNotU hpU
    rw [O0Root, Finset.mem_sdiff]
    exact ⟨hrI, hrU⟩

lemma blockInS_blockU (D : Finset V) (Uset : Finset V)
    (hUset : Uset ∈ rt.components D) (A : Finset ↥rt.I)
    (hAD : A.image Subtype.val ⊆ D) :
    rt.blockInS D (rt.sepS Uset A) (rt.blockU D Uset hUset) := by
  unfold blockU
  rw [rt.blockInS_sepS_old D Uset hUset A hAD]

lemma mem_sepS_of_mem_A {Uset : Finset V} {A : Finset ↥rt.I} {y : ↥rt.I}
    (hyA : y ∈ A) : y ∈ rt.sepS Uset A := by
  rw [sepS, Finset.mem_union]
  exact Or.inr hyA

noncomputable def sideEventXy
    (D : Finset V) (Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hyA : y ∈ A) (a : U) :
    Finset (SideS (rt := rt) U D (rt.sepS Uset A)) :=
  Finset.univ.filter (fun α : SideS (rt := rt) U D (rt.sepS Uset A) =>
    α.1 ⟨y, rt.mem_sepS_of_mem_A hyA⟩ = a)

noncomputable def sideEventWU
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (f : ↥(rt.Rset Uset) → U) :
    Finset (SideS (rt := rt) U D (rt.sepS Uset A)) :=
  Finset.univ.filter (fun α : SideS (rt := rt) U D (rt.sepS Uset A) =>
    α.2 ⟨rt.blockU D Uset hUset, rt.blockInS_blockU D Uset hUset A hAD⟩ =
      rt.rootBlockFunEquiv (U := U) Uset f)

noncomputable def sideEventO0
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y)) :=
  Finset.univ.filter (fun β : SideC (rt := rt) U D (rt.sepS Uset A)
      (rt.sepR Uset A y) =>
    (∀ v : ↥(rt.O0X D Uset A y),
      β.1 (rt.O0XtoR D Uset A y hUset hDI v) = xOut v) ∧
    (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      β.2 b = fun r : ↥(rt.rootBlockIndex D b) =>
        wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩))

noncomputable def blockEventO0
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    Finset (BlockPhase (rt := rt) U D) :=
  Finset.univ.filter (fun p : BlockPhase (rt := rt) U D =>
    (∀ v : ↥(rt.O0X D Uset A y),
      p.1 (rt.O0XtoR D Uset A y hUset hDI v).1 = xOut v) ∧
    (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      p.2 b = fun r : ↥(rt.rootBlockIndex D b) =>
        wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩))

noncomputable def eventO0
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    (∀ v : ↥(rt.O0X D Uset A y),
      ω.1 (rt.O0XtoR D Uset A y hUset hDI v).1 = xOut v) ∧
    (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) ω.2 b =
        fun r : ↥(rt.rootBlockIndex D b) =>
          wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩))

noncomputable def xOutFull
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hDI : D ⊆ rt.I)
    (z : ↥(rt.sepZ Uset y) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U) :
    ↥(D \ A.image Subtype.val) → U :=
  fun v =>
    if hZ : v.1 ∈ rt.Bset Uset \ {y.1} then
      z ⟨⟨v.1, hDI (Finset.mem_sdiff.mp v.2).1⟩, by
        rw [sepZ, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hZ⟩⟩
    else
      xOut ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hZ⟩⟩

noncomputable def wOutFull
    (A : Finset ↥rt.I) (Uset : Finset V)
    (f : ↥(rt.Rset Uset) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    ↥(rt.Rset (rt.I \ A.image Subtype.val)) → U :=
  fun r =>
    if h : r.1 ∈ rt.Rset Uset then
      f ⟨r.1, h⟩
    else
      wOut ⟨r.1, Finset.mem_sdiff.mpr ⟨r.2, h⟩⟩

lemma Z_subset_DminusA
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A) :
    rt.Bset Uset \ {y.1} ⊆ D \ A.image Subtype.val := by
  intro v hv
  have hvB : v ∈ rt.Bset Uset := (Finset.mem_sdiff.mp hv).1
  have hvne : v ≠ y.1 := by
    simpa using (Finset.mem_sdiff.mp hv).2
  refine Finset.mem_sdiff.mpr ⟨rt.component_Bset_subset_D hUset hvB, ?_⟩
  intro hA
  rcases Finset.mem_image.mp hA with ⟨a, ha, hap⟩
  have hnot := hBA v hvB hvne
  have hae : a = ⟨v, rt.Bset_subset_I Uset hvB⟩ := Subtype.ext hap
  exact hnot (by simpa [hae] using ha)

lemma xOutFull_apply_of_Z
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hDI : D ⊆ rt.I)
    (z : ↥(rt.sepZ Uset y) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (v : ↥(D \ A.image Subtype.val))
    (hZ : v.1 ∈ rt.Bset Uset \ {y.1}) :
    rt.xOutFull D Uset A y hDI z xOut v =
      z ⟨⟨v.1, hDI (Finset.mem_sdiff.mp v.2).1⟩, by
        rw [sepZ, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hZ⟩⟩ := by
  unfold xOutFull
  exact dif_pos hZ

lemma xOutFull_apply_of_notZ
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hDI : D ⊆ rt.I)
    (z : ↥(rt.sepZ Uset y) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (v : ↥(D \ A.image Subtype.val))
    (hZ : v.1 ∉ rt.Bset Uset \ {y.1}) :
    rt.xOutFull D Uset A y hDI z xOut v =
      xOut ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hZ⟩⟩ := by
  unfold xOutFull
  exact dif_neg hZ

noncomputable def phaseSeparatorEvent
    (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → U)
    (AS : Finset (SideS (rt := rt) U D S))
    (DS : Finset (SideC (rt := rt) U D S R)) :
    Finset (BlockPhase (rt := rt) U D) :=
  Finset.univ.filter (fun p : BlockPhase (rt := rt) U D =>
    if hp : (fun v : ↥Z => p.1 v.1) = z then
      (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨p, hp⟩).1 ∈ AS ∧
        (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨p, hp⟩).2 ∈ DS
    else False)

noncomputable def blockEventXy (D : Finset V) (y : ↥rt.I) (a : U) :
    Finset (BlockPhase (rt := rt) U D) :=
  Finset.univ.filter (fun p : BlockPhase (rt := rt) U D => p.1 y = a)

noncomputable def sepEventBS
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (y : ↥rt.I)
    (f : ↥(rt.Rset Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y))) :
    Finset (BlockPhase (rt := rt) U D) :=
  rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y) (rt.sepZ Uset y)
    hSR hSZ hRZ hpart z (rt.sideEventWU D Uset hUset A hAD f) DS

noncomputable def sepEventABS
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (y : ↥rt.I) (hyA : y ∈ A) (a : U) (f : ↥(rt.Rset Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y))) :
    Finset (BlockPhase (rt := rt) U D) :=
  rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y) (rt.sepZ Uset y)
    hSR hSZ hRZ hpart z
    (rt.sideEventXy D Uset A y hyA a ∩ rt.sideEventWU D Uset hUset A hAD f) DS

lemma phaseSeparatorEvent_imp
    (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → U)
    (AS : Finset (SideS (rt := rt) U D S))
    (DS : Finset (SideC (rt := rt) U D S R))
    {p : BlockPhase (rt := rt) U D}
    (hp : p ∈ rt.phaseSeparatorEvent D S R Z hSR hSZ hRZ hpart z AS DS) :
    (fun v : ↥Z => p.1 v.1) = z := by
  classical
  unfold phaseSeparatorEvent at hp
  by_cases hP : (fun v : ↥Z => p.1 v.1) = z
  · exact hP
  · exfalso
    have hmem := (Finset.mem_filter.mp hp).2
    rw [dif_neg hP] at hmem
    exact hmem

lemma phaseSeparatorEvent_mem
    (D : Finset V) (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → U)
    (AS : Finset (SideS (rt := rt) U D S))
    (DS : Finset (SideC (rt := rt) U D S R))
    (p : {p : BlockPhase (rt := rt) U D // (fun v : ↥Z => p.1 v.1) = z}) :
    p.1 ∈ rt.phaseSeparatorEvent D S R Z hSR hSZ hRZ hpart z AS DS ↔
      (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z p).1 ∈ AS ∧
        (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z p).2 ∈ DS := by
  classical
  unfold phaseSeparatorEvent
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dif_pos p.2]

lemma sideEventXy_mem_iff
    (D : Finset V) (Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hyA : y ∈ A) (a : U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (p : {p : BlockPhase (rt := rt) U D //
      (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z}) :
    (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z p).1 ∈
        rt.sideEventXy D Uset A y hyA a ↔
      p.1.1 y = a := by
  classical
  have hx := congrFun
    (rt.phaseFiberSplitEquiv_xS U D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z p)
    ⟨y, rt.mem_sepS_of_mem_A hyA⟩
  unfold sideEventXy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hx]

lemma sideEventWU_mem_iff
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (y : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (p : {p : BlockPhase (rt := rt) U D //
      (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z}) :
    (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z p).1 ∈
        rt.sideEventWU D Uset hUset A hAD f ↔
      p.1.2 (rt.blockU D Uset hUset) =
        rt.rootBlockFunEquiv (U := U) Uset f := by
  classical
  have hyS := congrFun
    (rt.phaseFiberSplitEquiv_yS U D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z p)
    ⟨rt.blockU D Uset hUset, rt.blockInS_blockU D Uset hUset A hAD⟩
  unfold sideEventWU
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hyS]

set_option maxHeartbeats 40000000 in
lemma phaseSeparatorEvent_WU_inter_blockXy
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (y : ↥rt.I) (hyA : y ∈ A) (a : U) (f : ↥(rt.Rset Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y))) :
    (rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z
          (rt.sideEventWU D Uset hUset A hAD f) DS) ∩
        (rt.blockEventXy D y a) =
      rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventXy D Uset A y hyA a ∩
          rt.sideEventWU D Uset hUset A hAD f) DS := by
  classical
  ext p
  by_cases hP : (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z
  · let psub : {p : BlockPhase (rt := rt) U D //
        (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z} := ⟨p, hP⟩
    have hmemBS := rt.phaseSeparatorEvent_mem D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
      (rt.sideEventWU D Uset hUset A hAD f) DS psub
    have hmemAB := rt.phaseSeparatorEvent_mem D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
      (rt.sideEventXy D Uset A y hyA a ∩
        rt.sideEventWU D Uset hUset A hAD f) DS psub
    have hxy := rt.sideEventXy_mem_iff D Uset A y hyA a hSR hSZ hRZ hpart z psub
    constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hpBS, hpBlock⟩
      have hpa : p.1 y = a := by
        have h := hpBlock
        unfold blockEventXy at h
        exact (Finset.mem_filter.mp h).2
      have hBS' := hmemBS.mp hpBS
      have hxy' : (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z psub).1 ∈
          rt.sideEventXy D Uset A y hyA a := hxy.mpr hpa
      exact hmemAB.mpr ⟨Finset.mem_inter.mpr ⟨hxy', hBS'.1⟩, hBS'.2⟩
    · intro hpAB
      have hAB' := hmemAB.mp hpAB
      rcases Finset.mem_inter.mp hAB'.1 with ⟨hAS, hBS⟩
      have hBS' : p ∈ rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z
          (rt.sideEventWU D Uset hUset A hAD f) DS :=
        hmemBS.mpr ⟨hBS, hAB'.2⟩
      have hpa : p.1 y = a := hxy.mp hAS
      have hblock : p ∈ rt.blockEventXy D y a := by
        unfold blockEventXy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩
      exact Finset.mem_inter.mpr ⟨hBS', hblock⟩
  · constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hpBS, _⟩
      exact (hP (rt.phaseSeparatorEvent_imp D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventWU D Uset hUset A hAD f) DS hpBS)).elim
    · intro hpAB
      exact (hP (rt.phaseSeparatorEvent_imp D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventXy D Uset A y hyA a ∩
          rt.sideEventWU D Uset hUset A hAD f) DS hpAB)).elim

lemma sepEventBS_inter_blockXy
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (y : ↥rt.I) (hyA : y ∈ A) (a : U) (f : ↥(rt.Rset Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y))) :
    rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS ∩
        rt.blockEventXy D y a =
      rt.sepEventABS D Uset hUset A hAD y hyA a f hSR hSZ hRZ hpart z DS := by
  classical
  simpa [sepEventBS, sepEventABS] using
    rt.phaseSeparatorEvent_WU_inter_blockXy D Uset hUset A hAD y hyA a f
      hSR hSZ hRZ hpart z DS

set_option maxHeartbeats 40000000 in
lemma phaseSeparatorEvent_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (S R Z : Finset ↥rt.I)
    (hSR : Disjoint S R) (hSZ : Disjoint S Z) (hRZ : Disjoint R Z)
    (hpart : S ∪ R ∪ Z = Finset.univ) (z : ↥Z → U)
    (AS : Finset (SideS (rt := rt) U D S))
    (DS : Finset (SideC (rt := rt) U D S R)) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.phaseSeparatorEvent D S R Z hSR hSZ hRZ hpart z AS DS) =
      ∑ α ∈ AS, ∑ β ∈ DS,
        rt.phaseSideMass B hpos hE D K S R Z hSR hSZ hRZ hpart z α β := by
  classical
  let p := rt.phaseLawBlock B hpos hE D K
  let e := rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z
  let E := rt.phaseSeparatorEvent D S R Z hSR hSZ hRZ hpart z AS DS
  let f := rt.phaseSideMass B hpos hE D K S R Z hSR hSZ hRZ hpart z
  have hprob := prob_eq_sum_equiv
    (P := fun q : BlockPhase (rt := rt) U D => (fun v : ↥Z => q.1 v.1) = z)
    (p := p) (e := e) (E := E) ?_ AS DS ?_ f ?_
  · simpa [p, e, E, f] using hprob
  · intro q hq
    by_cases hP : (fun v : ↥Z => q.1 v.1) = z
    · exact hP
    · exfalso
      have hmem : (if hp : (fun v : ↥Z => q.1 v.1) = z then
          (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q, hp⟩).1 ∈ AS ∧
            (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q, hp⟩).2 ∈ DS
        else False) := by
        have hq' := hq
        dsimp only [E] at hq'
        change q ∈ Finset.univ.filter (fun p : BlockPhase (rt := rt) U D =>
          if hp : (fun v : ↥Z => p.1 v.1) = z then
            (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨p, hp⟩).1 ∈ AS ∧
              (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨p, hp⟩).2 ∈ DS
          else False) at hq'
        exact (Finset.mem_filter.mp hq').2
      rw [dif_neg hP] at hmem
      exact hmem
  · intro α β
    let q := e.symm (α, β)
    have hqP : (fun v : ↥Z => q.1.1 v.1) = z := q.2
    have hmemIf : q.1 ∈ E ↔
        (if hp : (fun v : ↥Z => q.1.1 v.1) = z then
          (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hp⟩).1 ∈ AS ∧
            (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hp⟩).2 ∈ DS
        else False) := by
      change q.1 ∈ Finset.univ.filter (fun p : BlockPhase (rt := rt) U D =>
        if hp : (fun v : ↥Z => p.1 v.1) = z then
          (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨p, hp⟩).1 ∈ AS ∧
            (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨p, hp⟩).2 ∈ DS
        else False) ↔
        (if hp : (fun v : ↥Z => q.1.1 v.1) = z then
          (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hp⟩).1 ∈ AS ∧
            (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hp⟩).2 ∈ DS
        else False)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmemE : q.1 ∈ E ↔
        (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hqP⟩).1 ∈ AS ∧
          (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hqP⟩).2 ∈ DS := by
      rw [hmemIf, dif_pos hqP]
    have hqeq : (⟨q.1, hqP⟩ : {p : BlockPhase (rt := rt) U D //
        (fun v : ↥Z => p.1 v.1) = z}) = q := Subtype.ext rfl
    have heq : (rt.phaseFiberSplitEquiv D S R Z hSR hSZ hRZ hpart z ⟨q.1, hqP⟩) =
        (α, β) := by
      rw [hqeq]
      exact e.apply_symm_apply (α, β)
    have hmemE' : q.1 ∈ E ↔ α ∈ AS ∧ β ∈ DS := by
      rw [hmemE, heq]
    simpa [q] using hmemE'
  · intro α β
    rfl

set_option maxHeartbeats 40000000 in
theorem phaseSeparator_event_indep
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hAD : A.image Subtype.val ⊆ D)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (AS BS : Finset (SideS (rt := rt) U D (rt.sepS Uset A)))
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y))) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z (AS ∩ BS) DS) *
      (rt.phaseLawBlock B hpos hE D K).prob
        (rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z BS Finset.univ) =
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z (AS ∩ BS) Finset.univ) *
      (rt.phaseLawBlock B hpos hE D K).prob
        (rt.phaseSeparatorEvent D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z BS DS) := by
  classical
  rw [rt.phaseSeparatorEvent_sum B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z (AS ∩ BS) DS,
      rt.phaseSeparatorEvent_sum B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z BS Finset.univ,
      rt.phaseSeparatorEvent_sum B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z (AS ∩ BS) Finset.univ,
      rt.phaseSeparatorEvent_sum B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z BS DS]
  exact LeafCondition.rectangle_sum_identity_subset
    (fun α β => rt.phaseSideMass B hpos hE D K (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z α β)
    (fun α α' β β' => rt.separator_side_rectangle B hpos hE D K Uset hUset A y u hyA
      huU hBA hnoCross hAD hSR hSZ hRZ hpart z α α' β β')
    (AS ∩ BS) BS DS Finset.univ

lemma sepEvent_indep
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hAD : A.image Subtype.val ⊆ D)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (a : U) (f : ↥(rt.Rset Uset) → U)
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y))) :
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.sepEventABS D Uset hUset A hAD y hyA a f hSR hSZ hRZ hpart z DS) *
      (rt.phaseLawBlock B hpos hE D K).prob
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ) =
    (rt.phaseLawBlock B hpos hE D K).prob
        (rt.sepEventABS D Uset hUset A hAD y hyA a f hSR hSZ hRZ hpart z Finset.univ) *
      (rt.phaseLawBlock B hpos hE D K).prob
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS) := by
  classical
  simpa [sepEventBS, sepEventABS] using
    rt.phaseSeparator_event_indep B hpos hE D K Uset hUset A y u hyA huU
      hBA hnoCross hAD hSR hSZ hRZ hpart z
      (rt.sideEventXy D Uset A y hyA a)
      (rt.sideEventWU D Uset hUset A hAD f) DS

set_option maxHeartbeats 40000000 in
theorem sepEvent_cond_indep_Xy
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hAD : A.image Subtype.val ⊆ D)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (a : U) (f : ↥(rt.Rset Uset) → U)
    (DS : Finset (SideC (rt := rt) U D (rt.sepS Uset A) (rt.sepR Uset A y)))
    (hposBS : 0 < (rt.phaseLawBlock B hpos hE D K).prob
      (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS))
    (hposBS0 : 0 < (rt.phaseLawBlock B hpos hE D K).prob
      (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ)) :
    LeafCondition.condProb (rt.phaseLawBlock B hpos hE D K)
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS)
        (rt.blockEventXy D y a) =
      LeafCondition.condProb (rt.phaseLawBlock B hpos hE D K)
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ)
        (rt.blockEventXy D y a) := by
  classical
  unfold LeafCondition.condProb
  rw [rt.sepEventBS_inter_blockXy D Uset hUset A hAD y hyA a f
        hSR hSZ hRZ hpart z DS,
      rt.sepEventBS_inter_blockXy D Uset hUset A hAD y hyA a f
        hSR hSZ hRZ hpart z Finset.univ]
  have hIndep := rt.sepEvent_indep B hpos hE D K Uset hUset A y u hyA huU
    hBA hnoCross hAD hSR hSZ hRZ hpart z a f DS
  have hneBS : (rt.phaseLawBlock B hpos hE D K).prob
      (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS) ≠ 0 :=
    ne_of_gt hposBS
  have hneBS0 : (rt.phaseLawBlock B hpos hE D K).prob
      (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ) ≠ 0 :=
    ne_of_gt hposBS0
  rw [div_eq_div_iff hneBS hneBS0]
  exact hIndep

set_option maxHeartbeats 30000000 in
lemma phaseBlockEquiv_image_eventWZ
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (y : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.sepZ Uset y) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ) :
    (rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)).image
        (rt.phaseBlockEquiv (U := U) D) =
      rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ := by
  classical
  let eB := rt.phaseBlockEquiv (U := U) D
  ext p
  have hmem_image : p ∈ (rt.eventW D hUset f ∩
        rt.eventZ Uset y.1 (rt.zToB Uset y z)).image eB ↔
      eB.symm p ∈ rt.eventW D hUset f ∩
        rt.eventZ Uset y.1 (rt.zToB Uset y z) := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ω, hω, hωp⟩
      rw [← hωp]
      simpa using hω
    · intro h
      exact ⟨eB.symm p, h, eB.apply_symm_apply p⟩
  rw [hmem_image]
  constructor
  · intro hω
    have hWm := (Finset.mem_filter.mp (Finset.mem_inter.mp hω).1).2
    have hZm := (Finset.mem_filter.mp (Finset.mem_inter.mp hω).2).2
    have hP : (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z := by
      have hx : (eB.symm p).1 = p.1 := rfl
      rw [hx] at hZm
      exact (rt.zOnB_eq_zToB_iff Uset y z p.1).mp hZm
    let psub : {p : BlockPhase (rt := rt) U D //
        (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z} := ⟨p, hP⟩
    have hpW : p.2 (rt.blockU D Uset hUset) =
        rt.rootBlockFunEquiv (U := U) Uset f := by
      have hblock : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) ((eB.symm p).2) = p.2 := by
        have h := eB.apply_symm_apply p
        exact congrArg Prod.snd h
      have hW := hWm
      rw [hblock] at hW
      simpa [blockU] using hW
    have hsideBS :
        (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z psub).1 ∈
          rt.sideEventWU D Uset hUset A hAD f :=
      (rt.sideEventWU_mem_iff D Uset hUset A hAD y f hSR hSZ hRZ hpart z psub).mpr hpW
    have hmemBS : p ∈ rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ :=
      (rt.phaseSeparatorEvent_mem D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventWU D Uset hUset A hAD f) Finset.univ psub).mpr
        ⟨hsideBS, Finset.mem_univ _⟩
    unfold sepEventBS
    exact hmemBS
  · intro hp
    have hP : (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z := by
      have h := hp
      unfold sepEventBS at h
      exact rt.phaseSeparatorEvent_imp D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventWU D Uset hUset A hAD f) Finset.univ h
    let psub : {p : BlockPhase (rt := rt) U D //
        (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z} := ⟨p, hP⟩
    have hsideBS :
        (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z psub).1 ∈
          rt.sideEventWU D Uset hUset A hAD f := by
      have h := rt.phaseSeparatorEvent_mem D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventWU D Uset hUset A hAD f) Finset.univ psub
      exact (h.mp hp).1
    have hpW : p.2 (rt.blockU D Uset hUset) =
        rt.rootBlockFunEquiv (U := U) Uset f :=
      (rt.sideEventWU_mem_iff D Uset hUset A hAD y f hSR hSZ hRZ hpart z psub).mp hsideBS
    have hW : eB.symm p ∈ rt.eventW D hUset f := by
      unfold eventW
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hblock : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) ((eB.symm p).2) = p.2 := by
        have h := eB.apply_symm_apply p
        exact congrArg Prod.snd h
      rw [hblock]
      simpa [blockU] using hpW
    have hZ : eB.symm p ∈ rt.eventZ Uset y.1 (rt.zToB Uset y z) := by
      unfold eventZ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hx : (eB.symm p).1 = p.1 := rfl
      rw [hx]
      exact (rt.zOnB_eq_zToB_iff Uset y z p.1).mpr hP
    exact Finset.mem_inter.mpr ⟨hW, hZ⟩

set_option maxHeartbeats 20000000 in
lemma phaseBlockEquiv_image_eventO0
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    (rt.eventO0 D Uset hUset A hAD hDI y xOut wOut).image
        (rt.phaseBlockEquiv (U := U) D) =
      rt.blockEventO0 D Uset hUset A hAD hDI y xOut wOut := by
  classical
  let eB := rt.phaseBlockEquiv (U := U) D
  ext p
  have hmem_image : p ∈ (rt.eventO0 D Uset hUset A hAD hDI y xOut wOut).image eB ↔
      eB.symm p ∈ rt.eventO0 D Uset hUset A hAD hDI y xOut wOut := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ω, hω, hωp⟩
      rw [← hωp]
      simpa using hω
    · intro h
      exact ⟨eB.symm p, h, eB.apply_symm_apply p⟩
  rw [hmem_image]
  constructor
  · intro hω
    unfold eventO0 at hω
    have h := (Finset.mem_filter.mp hω).2
    unfold blockEventO0
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    constructor
    · intro v
      have hx : (eB.symm p).1 = p.1 := rfl
      simpa [hx] using h.1 v
    · intro b
      have hb := h.2 b
      have hblock : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) ((eB.symm p).2) = p.2 := by
        have hh := eB.apply_symm_apply p
        exact congrArg Prod.snd hh
      rw [hblock] at hb
      exact hb
  · intro hp
    unfold blockEventO0 at hp
    have h := (Finset.mem_filter.mp hp).2
    unfold eventO0
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    constructor
    · intro v
      have hx : (eB.symm p).1 = p.1 := rfl
      simpa [hx] using h.1 v
    · intro b
      have hb := h.2 b
      have hblock : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) ((eB.symm p).2) = p.2 := by
        have hh := eB.apply_symm_apply p
        exact congrArg Prod.snd hh
      rw [hblock]
      exact hb

set_option maxHeartbeats 20000000 in
lemma sideEventO0_mem_iff
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (p : {p : BlockPhase (rt := rt) U D //
      (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z}) :
    (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z p).2 ∈
        rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut ↔
      (∀ v : ↥(rt.O0X D Uset A y),
        p.1.1 (rt.O0XtoR D Uset A y hUset hDI v).1 = xOut v) ∧
      (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
        p.1.2 b = fun r : ↥(rt.rootBlockIndex D b) =>
          wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩) := by
  classical
  unfold sideEventO0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rt.phaseFiberSplitEquiv_xR U D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z p,
      rt.phaseFiberSplitEquiv_yC U D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z p]

set_option maxHeartbeats 40000000 in
lemma sepEventBS_inter_blockEventO0
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (f : ↥(rt.Rset Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U) :
    rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ ∩
        rt.blockEventO0 D Uset hUset A hAD hDI y xOut wOut =
      rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z
        (rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut) := by
  classical
  ext p
  by_cases hP : (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z
  · let psub : {p : BlockPhase (rt := rt) U D //
        (fun v : ↥(rt.sepZ Uset y) => p.1 v.1) = z} := ⟨p, hP⟩
    have hUniv := rt.phaseSeparatorEvent_mem D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
      (rt.sideEventWU D Uset hUset A hAD f) Finset.univ psub
    have hDS := rt.phaseSeparatorEvent_mem D (rt.sepS Uset A) (rt.sepR Uset A y)
      (rt.sepZ Uset y) hSR hSZ hRZ hpart z
      (rt.sideEventWU D Uset hUset A hAD f)
      (rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut) psub
    have hO0 := rt.sideEventO0_mem_iff D Uset hUset A hAD hDI y xOut wOut
      hSR hSZ hRZ hpart z psub
    have hBlockIff : p ∈ rt.blockEventO0 D Uset hUset A hAD hDI y xOut wOut ↔
        (∀ v : ↥(rt.O0X D Uset A y),
          p.1 (rt.O0XtoR D Uset A y hUset hDI v).1 = xOut v) ∧
        (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
          p.2 b = fun r : ↥(rt.rootBlockIndex D b) =>
            wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩) := by
      unfold blockEventO0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hO0' : p ∈ rt.blockEventO0 D Uset hUset A hAD hDI y xOut wOut ↔
        (rt.phaseFiberSplitEquiv D (rt.sepS Uset A) (rt.sepR Uset A y)
          (rt.sepZ Uset y) hSR hSZ hRZ hpart z psub).2 ∈
          rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut :=
      hBlockIff.trans hO0.symm
    constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hE, hBlock⟩
      have hBS := (hUniv.mp hE).1
      have hSide := hO0'.mp hBlock
      exact hDS.mpr ⟨hBS, hSide⟩
    · intro hDSmem
      have h := hDS.mp hDSmem
      have hE : p ∈ rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ :=
        hUniv.mpr ⟨h.1, Finset.mem_univ _⟩
      exact Finset.mem_inter.mpr ⟨hE, hO0'.mpr h.2⟩
  · constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hE, _⟩
      have hE' := hE
      unfold sepEventBS at hE'
      exact (hP (rt.phaseSeparatorEvent_imp D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventWU D Uset hUset A hAD f) Finset.univ hE')).elim
    · intro hDSmem
      have h := hDSmem
      unfold sepEventBS at h
      exact (hP (rt.phaseSeparatorEvent_imp D (rt.sepS Uset A) (rt.sepR Uset A y)
        (rt.sepZ Uset y) hSR hSZ hRZ hpart z
        (rt.sideEventWU D Uset hUset A hAD f)
        (rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut) h)).elim

set_option maxHeartbeats 40000000 in
lemma phaseBlockEquiv_image_eventWZO0
    (D : Finset V) (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (y : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.sepZ Uset y) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ) :
    ((rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)) ∩
        rt.eventO0 D Uset hUset A hAD hDI y xOut wOut).image
      (rt.phaseBlockEquiv (U := U) D) =
    rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z
      (rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut) := by
  classical
  have hWZ := rt.phaseBlockEquiv_image_eventWZ D Uset hUset A hAD y f z
    hSR hSZ hRZ hpart
  have hO0 := rt.phaseBlockEquiv_image_eventO0 D Uset hUset A hAD hDI y xOut wOut
  have hInter : ((rt.eventW D hUset f ∩
        rt.eventZ Uset y.1 (rt.zToB Uset y z)) ∩
        rt.eventO0 D Uset hUset A hAD hDI y xOut wOut).image
        (rt.phaseBlockEquiv (U := U) D) =
      ((rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)).image
          (rt.phaseBlockEquiv (U := U) D)) ∩
        (rt.eventO0 D Uset hUset A hAD hDI y xOut wOut).image
          (rt.phaseBlockEquiv (U := U) D) := by
    rw [Finset.image_inter _ _ (rt.phaseBlockEquiv (U := U) D).injective]
  rw [hInter, hWZ, hO0,
    rt.sepEventBS_inter_blockEventO0 D Uset hUset A hAD hDI y xOut wOut f
      hSR hSZ hRZ hpart z]

lemma phaseBlockEquiv_image_eventXy
    (D : Finset V) (y : ↥rt.I) (a : U) :
    (rt.eventXy y a).image (rt.phaseBlockEquiv (U := U) D) =
      rt.blockEventXy D y a := by
  classical
  let eB := rt.phaseBlockEquiv (U := U) D
  ext p
  have hmem_image : p ∈ (rt.eventXy y a).image eB ↔
      eB.symm p ∈ rt.eventXy y a := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ω, hω, hωp⟩
      rw [← hωp]
      simpa using hω
    · intro h
      exact ⟨eB.symm p, h, eB.apply_symm_apply p⟩
  rw [hmem_image]
  unfold eventXy blockEventXy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : (eB.symm p).1 = p.1 := rfl
  rw [hx]

set_option maxHeartbeats 40000000 in
theorem phaseLaw_cond_indep_O0
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y))
    (hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y))
    (hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y))
    (hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ)
    (z : ↥(rt.sepZ Uset y) → U)
    (a : U) (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (hposBD : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      ((rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)) ∩
        rt.eventO0 D Uset hUset A hAD hDI y xOut wOut))
    (hposB : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z))) :
    LeafCondition.condProb (rt.innerPhaseLaw B hpos hE D K)
        ((rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)) ∩
          rt.eventO0 D Uset hUset A hAD hDI y xOut wOut)
        (rt.eventXy y a) =
      rt.theta B hpos hE D K hUset y f (rt.zToB Uset y z) a := by
  classical
  let pO := rt.innerPhaseLaw B hpos hE D K
  let pB := rt.phaseLawBlock B hpos hE D K
  let eB := rt.phaseBlockEquiv (U := U) D
  let S1 := rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)
  let S0 := S1 ∩ rt.eventO0 D Uset hUset A hAD hDI y xOut wOut
  let T := rt.eventXy y a
  let DS := rt.sideEventO0 D Uset hUset A hAD hDI y xOut wOut
  let E1 := rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ
  let E0 := rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS
  let EB := rt.blockEventXy D y a
  change LeafCondition.condProb pO S0 T =
    rt.theta B hpos hE D K hUset y f (rt.zToB Uset y z) a
  have hWZ := rt.phaseBlockEquiv_image_eventWZ D Uset hUset A hAD y f z
    hSR hSZ hRZ hpart
  have hWZO0 := rt.phaseBlockEquiv_image_eventWZO0 D Uset hUset A hAD hDI y f
    z xOut wOut hSR hSZ hRZ hpart
  have hXy := rt.phaseBlockEquiv_image_eventXy (U := U) D y a
  have hp0 : pB.prob E1 = pO.prob S1 := by
    have h := LeafCondition.prob_map_equiv_image pO eB S1
    rw [hWZ] at h
    change (FinProb.map (⇑eB) pO).prob
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ) =
      pO.prob S1
    exact h
  have hp1 : pB.prob E0 = pO.prob S0 := by
    have h := LeafCondition.prob_map_equiv_image pO eB S0
    rw [hWZO0] at h
    change (FinProb.map (⇑eB) pO).prob
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS) =
      pO.prob S0
    exact h
  have hposBS0 : 0 < pB.prob E1 := by
    rw [hp0]
    exact hposB
  have hposBS : 0 < pB.prob E0 := by
    rw [hp1]
    exact hposBD
  have hBlock := rt.sepEvent_cond_indep_Xy B hpos hE D K Uset hUset A y u
    hyA huU hBA hnoCross hAD hSR hSZ hRZ hpart z a f DS hposBS hposBS0
  have hL : LeafCondition.condProb pB E0 EB = LeafCondition.condProb pO S0 T := by
    have h := LeafCondition.condProb_map_equiv_image pO eB S0 T
    rw [hWZO0, hXy] at h
    change LeafCondition.condProb (FinProb.map (⇑eB) pO)
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z DS)
        (rt.blockEventXy D y a) = LeafCondition.condProb pO S0 T
    exact h
  have hR : LeafCondition.condProb pB E1 EB = LeafCondition.condProb pO S1 T := by
    have h := LeafCondition.condProb_map_equiv_image pO eB S1 T
    rw [hWZ, hXy] at h
    change LeafCondition.condProb (FinProb.map (⇑eB) pO)
        (rt.sepEventBS D Uset hUset A hAD y f hSR hSZ hRZ hpart z Finset.univ)
        (rt.blockEventXy D y a) = LeafCondition.condProb pO S1 T
    exact h
  rw [hL, hR] at hBlock
  have htheta : rt.theta B hpos hE D K hUset y f (rt.zToB Uset y z) a =
      LeafCondition.condProb pO S1 T := by
    unfold theta
    rfl
  rw [htheta]
  exact hBlock

set_option maxHeartbeats 40000000 in
lemma xOutFull_event_iff
    (D Uset : Finset V) (A : Finset ↥rt.I) (y : ↥rt.I)
    (hUset : Uset ∈ rt.components D) (hDI : D ⊆ rt.I)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (z : ↥(rt.sepZ Uset y) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (ω : rt.Sample U) :
    (fun u : ↥(D \ A.image Subtype.val) =>
        ω.1 ⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩) =
        rt.xOutFull D Uset A y hDI z xOut ↔
      rt.zOnB Uset y.1 ω.1 = rt.zToB Uset y z ∧
        (∀ v : ↥(rt.O0X D Uset A y),
          ω.1 (rt.O0XtoR D Uset A y hUset hDI v).1 = xOut v) := by
  classical
  have hZsub := rt.Z_subset_DminusA D Uset hUset A y hBA
  constructor
  · intro h
    constructor
    · funext b
      let Iz : ↥rt.I := ⟨b.1, rt.Bset_subset_I Uset (Finset.mem_sdiff.mp b.2).1⟩
      let Iu : ↥rt.I := ⟨b.1, hDI (Finset.mem_sdiff.mp (hZsub b.2)).1⟩
      let Zz : ↥(rt.sepZ Uset y) := ⟨Iz, by
        rw [sepZ, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, b.2⟩⟩
      let Zu : ↥(rt.sepZ Uset y) := ⟨Iu, by
        rw [sepZ, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, b.2⟩⟩
      let u : ↥(D \ A.image Subtype.val) := ⟨b.1, hZsub b.2⟩
      have hu := congrFun h u
      have hx := rt.xOutFull_apply_of_Z D Uset A y hDI z xOut u b.2
      unfold zOnB zToB
      calc
        ω.1 Iz = ω.1 Iu := by
          congr 1
        _ = rt.xOutFull D Uset A y hDI z xOut u := hu
        _ = z Zu := hx
        _ = z Zz := by
          congr 1
    · intro v
      have hvDA : v.1 ∈ D \ A.image Subtype.val := (Finset.mem_sdiff.mp v.2).1
      have hvNotZ : v.1 ∉ rt.Bset Uset \ {y.1} := (Finset.mem_sdiff.mp v.2).2
      let u : ↥(D \ A.image Subtype.val) := ⟨v.1, hvDA⟩
      have hu := congrFun h u
      have hx := rt.xOutFull_apply_of_notZ D Uset A y hDI z xOut u hvNotZ
      have hO0eq : (⟨v.1, Finset.mem_sdiff.mpr ⟨hvDA, hvNotZ⟩⟩ : ↥(rt.O0X D Uset A y)) = v :=
        Subtype.ext rfl
      rw [hO0eq] at hx
      exact hu.trans hx
  · rintro ⟨hZ, hX⟩
    funext u
    by_cases h : u.1 ∈ rt.Bset Uset \ {y.1}
    · let b : ↥(rt.Bset Uset \ {y.1}) := ⟨u.1, h⟩
      let Iz : ↥rt.I := ⟨u.1, rt.Bset_subset_I Uset (Finset.mem_sdiff.mp h).1⟩
      let Iu : ↥rt.I := ⟨u.1, hDI (Finset.mem_sdiff.mp u.2).1⟩
      let Zz : ↥(rt.sepZ Uset y) := ⟨Iz, by
        rw [sepZ, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h⟩⟩
      let Zu : ↥(rt.sepZ Uset y) := ⟨Iu, by
        rw [sepZ, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h⟩⟩
      have hz := congrFun hZ b
      have hx := rt.xOutFull_apply_of_Z D Uset A y hDI z xOut u h
      unfold zOnB zToB at hz
      calc
        ω.1 Iu = ω.1 Iz := by
          congr 1
        _ = z Zz := hz
        _ = z Zu := by
          congr 1
        _ = rt.xOutFull D Uset A y hDI z xOut u := hx.symm
    · have hvO0 : u.1 ∈ rt.O0X D Uset A y := Finset.mem_sdiff.mpr ⟨u.2, h⟩
      let v : ↥(rt.O0X D Uset A y) := ⟨u.1, hvO0⟩
      have hXv := hX v
      have hx := rt.xOutFull_apply_of_notZ D Uset A y hDI z xOut u h
      exact hXv.trans hx.symm

set_option maxHeartbeats 20000000 in
lemma blockOf_notInS_of_mem_Rset
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D)
    (r : ↥rt.R)
    (hrA : r.1 ∈ rt.Rset (rt.I \ A.image Subtype.val))
    (hrU : r.1 ∉ rt.Rset Uset) :
    ¬ rt.blockInS D (rt.sepS Uset A)
      (LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r) := by
  classical
  let b0 := LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r
  change ¬ rt.blockInS D (rt.sepS Uset A) b0
  have hmem0 : r ∈ rt.rootBlockIndex D b0 :=
    LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) r
  cases hb : b0 with
  | inl J =>
    have hmem : r ∈ rt.rootBlockIndex D (Sum.inl J) := by
      simpa [hb] using hmem0
    have hgoal : ¬ rt.blockInS D (rt.sepS Uset A) (Sum.inl J) := by
      have hJne : J.1 ≠ Uset := by
        intro hJU
        apply hrU
        have hmemJ : r.1 ∈ rt.Rset J.1 := rt.mem_rootBlock.mp hmem
        simpa [hJU] using hmemJ
      intro hbS
      exact hJne ((rt.blockInS_sepS_old D Uset hUset A hAD J).mp hbS)
    simpa [hb] using hgoal
  | inr r0 =>
    have hmem : r ∈ rt.rootBlockIndex D (Sum.inr r0) := by
      simpa [hb] using hmem0
    have hr_eq : r = ⟨r0.1, rt.Rset_subset_R D r0.2⟩ :=
      (rt.mem_rootBlockIndex_inr D r0 r).mp hmem
    have hpI : (rt.rootParent r).1 ∈ rt.I \ A.image Subtype.val :=
      (rt.mem_Rset_iff_rootParent_mem (rt.I \ A.image Subtype.val) r).mp hrA
    have hpNotA : (rt.rootParent r).1 ∉ A.image Subtype.val :=
      (Finset.mem_sdiff.mp hpI).2
    have hroot_eq : rt.rootParent r = rt.rootParent ⟨r0.1, rt.Rset_subset_R D r0.2⟩ := by
      rw [hr_eq]
    have hpNotA' : rt.rootParent ⟨r0.1, rt.Rset_subset_R D r0.2⟩ ∉ A := by
      intro hpA
      apply hpNotA
      rw [hroot_eq]
      exact Finset.mem_image.mpr ⟨_, hpA, rfl⟩
    have hgoal : ¬ rt.blockInS D (rt.sepS Uset A) (Sum.inr r0) := by
      intro hbS
      exact hpNotA' ((rt.blockInS_sepS_pending D Uset hUset A r0).mp hbS)
    simpa [hb] using hgoal

set_option maxHeartbeats 40000000 in
lemma wOutFull_eq_iff
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (f : ↥(rt.Rset Uset) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (w : ↥rt.R → U) :
    rt.restrictRset (rt.I \ A.image Subtype.val) w =
        rt.wOutFull A Uset f wOut ↔
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D) w (Sum.inl ⟨Uset, hUset⟩) =
        rt.rootBlockFunEquiv (U := U) Uset f) ∧
      (∀ b : {b : rt.BlockIndex D // ¬ rt.blockInS D (rt.sepS Uset A) b},
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w) b =
          fun r : ↥(rt.rootBlockIndex D b) =>
            wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩) := by
  classical
  constructor
  · intro hrest
    have hUA : Uset ⊆ rt.I \ A.image Subtype.val := by
      intro v hv
      have hvOld := rt.component_subset_I_sdiff hUset hv
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvOld).1, ?_⟩
      intro hvA
      exact (Finset.mem_sdiff.mp hvOld).2 (hAD hvA)
    constructor
    · have hrestU : rt.restrictW w Uset = f := by
        funext r
        let rA : ↥(rt.Rset (rt.I \ A.image Subtype.val)) :=
          ⟨r.1, rt.Rset_mono hUA r.2⟩
        have h := congrFun hrest rA
        have hleft : rt.restrictW w Uset r =
            rt.restrictRset (rt.I \ A.image Subtype.val) w rA := by
          change w ⟨r.1, rt.Rset_subset_R Uset r.2⟩ =
            w ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val) rA.2⟩
          congr 1
        have hright : rt.wOutFull A Uset f wOut rA = f r := by
          unfold wOutFull
          rw [dif_pos r.2]
        rw [hleft, h, hright]
      exact (rt.restrictW_eq_iff_blockEquiv D hUset w f).mp hrestU
    · intro b
      funext r
      have hO0 : r.1.1 ∈ rt.O0Root A Uset :=
        rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2
      have hRA : r.1.1 ∈ rt.Rset (rt.I \ A.image Subtype.val) :=
        (Finset.mem_sdiff.mp hO0).1
      have hnotU : r.1.1 ∉ rt.Rset Uset := (Finset.mem_sdiff.mp hO0).2
      let rA : ↥(rt.Rset (rt.I \ A.image Subtype.val)) := ⟨r.1.1, hRA⟩
      have h := congrFun hrest rA
      have hleft : (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w) b r =
          rt.restrictRset (rt.I \ A.image Subtype.val) w rA := by
        change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w) b r =
          w ⟨rA.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val) rA.2⟩
        rw [LeafCondition.blockEquiv_apply]
      have hright : rt.wOutFull A Uset f wOut rA =
          wOut ⟨r.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b b.2 r r.2⟩ := by
        unfold wOutFull
        rw [dif_neg hnotU]
      rw [hleft, h, hright]
  · rintro ⟨hU, hC⟩
    funext r
    by_cases hrU : r.1 ∈ rt.Rset Uset
    · have hrestU : rt.restrictW w Uset = f :=
        (rt.restrictW_eq_iff_blockEquiv D hUset w f).mpr hU
      have h := congrFun hrestU ⟨r.1, hrU⟩
      have hleft : rt.restrictRset (rt.I \ A.image Subtype.val) w r =
          rt.restrictW w Uset ⟨r.1, hrU⟩ := by
        change w ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val) r.2⟩ =
          w ⟨r.1, rt.Rset_subset_R Uset hrU⟩
        congr 1
      have hright : rt.wOutFull A Uset f wOut r = f ⟨r.1, hrU⟩ := by
        unfold wOutFull
        rw [dif_pos hrU]
      rw [hleft, h, hright]
    · let rRoot : ↥rt.R := ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val) r.2⟩
      let b0 := LeafCondition.blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
      have hmem0 : rRoot ∈ rt.rootBlockIndex D b0 :=
        LeafCondition.mem_blockOf (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D) rRoot
      have hnotS : ¬ rt.blockInS D (rt.sepS Uset A) b0 :=
        rt.blockOf_notInS_of_mem_Rset D Uset hUset A hAD rRoot r.2 hrU
      let r' : ↥(rt.rootBlockIndex D b0) := ⟨rRoot, hmem0⟩
      have hcomp := congrFun (hC ⟨b0, hnotS⟩) r'
      have hleft : rt.restrictRset (rt.I \ A.image Subtype.val) w r =
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w) b0 r' := by
        change w ⟨r.1, rt.Rset_subset_R (rt.I \ A.image Subtype.val) r.2⟩ =
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D) w) b0 r'
        rw [LeafCondition.blockEquiv_apply]
      have hright : rt.wOutFull A Uset f wOut r =
          wOut ⟨r'.1, rt.rootBlock_subset_O0Root D Uset hUset A hAD hDI b0 hnotS r' r'.2⟩ := by
        unfold wOutFull
        rw [dif_neg hrU]
      rw [hleft, hcomp, hright]

set_option maxHeartbeats 40000000 in
lemma eventOutside_eq_eventWZO0
    (D Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (hAD : A.image Subtype.val ⊆ D) (hDI : D ⊆ rt.I)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (z : ↥(rt.sepZ Uset y) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    rt.eventOutside D (A.image Subtype.val) hDI
        (rt.xOutFull D Uset A y hDI z xOut)
        (rt.wOutFull A Uset f wOut) =
      (rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y z)) ∩
        rt.eventO0 D Uset hUset A hAD hDI y xOut wOut := by
  classical
  ext ω
  have hx := rt.xOutFull_event_iff D Uset A y hUset hDI hBA z xOut ω
  have hw := rt.wOutFull_eq_iff D Uset hUset A hAD hDI f wOut ω.2
  unfold eventOutside eventW eventZ eventO0
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hXc, hWc⟩
    rcases hx.mp hXc with ⟨hZc, hO0Xc⟩
    rcases hw.mp hWc with ⟨hWUc, hO0Wc⟩
    exact ⟨⟨hWUc, hZc⟩, ⟨hO0Xc, hO0Wc⟩⟩
  · rintro ⟨⟨hWUc, hZc⟩, ⟨hO0Xc, hO0Wc⟩⟩
    exact ⟨hx.mpr ⟨hZc, hO0Xc⟩, hw.mpr ⟨hWUc, hO0Wc⟩⟩

noncomputable def outsideEvent
    (D Uset : Finset V) (hDI : D ⊆ rt.I)
    (A : Finset ↥rt.I) (y : ↥rt.I)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (f : ↥(rt.Rset Uset) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U) :
    Finset (rt.Sample U) :=
  rt.eventOutside D (A.image Subtype.val) hDI
    (rt.xOutFull D Uset A y hDI (rt.zOfB Uset y zV) xOut)
    (rt.wOutFull A Uset f wOut)

set_option maxHeartbeats 80000000 in
theorem phaseLaw_outside_factor
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (Uset : Finset V) (hUset : Uset ∈ rt.components D)
    (A : Finset ↥rt.I) (y u : ↥rt.I)
    (hAD : A.image Subtype.val ⊆ D)
    (hyA : y ∈ A) (huU : u.1 ∈ Uset) (hyB : y.1 ∈ rt.Bset Uset)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ y.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (hnoCross : ∀ a ∈ A,
      ∀ b ∈ Finset.univ \ (insert u A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (A1 : Finset ↥rt.I) (hyA1 : y ∉ A1)
    (hA1 : insert y A1 = A)
    (hH1 : ((innerGraph rt).induce (insert y A1 : Set ↥rt.I)).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A1) : Set ↥rt.I)).IsTree)
    (hnoCross1 : ∀ a ∈ A1,
      ∀ b ∈ Finset.univ \ (insert y A1 : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b)
    (f : ↥(rt.Rset Uset) → U)
    (zV : ↥(rt.Bset Uset \ {y.1}) → U)
    (xOut : ↥(rt.O0X D Uset A y) → U)
    (wOut : ↥(rt.O0Root A Uset) → U)
    (a : U) (x1 : ↥(insert y A1 : Set ↥rt.I) → U)
    (hx1 : x1 ⟨y, by simp⟩ = a)
    (hposO : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.outsideEvent D Uset hDI A y zV f xOut wOut))
    (h : rt.PhaseWeights U) (τ : ℝ)
    (hGamma : zV ∈ rt.Gamma B hpos hE D K h hUset y hyB τ f a)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.eventS1 y A1 x1 ∩
          rt.outsideEvent D Uset hDI A y zV f xOut wOut) =
      (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventS1 y A1 x1) *
        (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
        rt.theta B hpos hE D K hUset y f zV a / B.nu a := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let zI := rt.zOfB Uset y zV
  have hzEq : rt.zToB Uset y zI = zV := rt.zToB_zOfB Uset y zV
  have hCI : A.image Subtype.val ⊆ rt.I := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact a.2
  have hvC : y.1 ∈ A.image Subtype.val := Finset.mem_image.mpr ⟨y, hyA, rfl⟩
  have hCmem : ∀ x : ↥rt.I, x ∈ (insert y A1 : Set ↥rt.I) ↔
      x.1 ∈ A.image Subtype.val := by
    intro x
    constructor
    · intro hx
      have hxA : x ∈ A := by
        have hx' : x ∈ insert y A1 := by simpa using hx
        rw [hA1] at hx'
        exact hx'
      exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
      have hxa : a = x := Subtype.ext hax
      have hxA : x ∈ A := by
        rw [← hxa]
        exact ha
      have hxI : x ∈ insert y A1 := by
        rw [hA1]
        exact hxA
      simpa using hxI
  have hsep := rt.separator_partition D Uset hUset A y u hyA huU hBA hnoCross
  have hpart : rt.sepS Uset A ∪ rt.sepR Uset A y ∪ rt.sepZ Uset y = Finset.univ :=
    hsep.1
  have hSR : Disjoint (rt.sepS Uset A) (rt.sepR Uset A y) := hsep.2.1
  have hRZ : Disjoint (rt.sepR Uset A y) (rt.sepZ Uset y) := hsep.2.2.1
  have hSZ : Disjoint (rt.sepS Uset A) (rt.sepZ Uset y) := hsep.2.2.2.1
  have hEventEqZ : rt.outsideEvent D Uset hDI A y zV f xOut wOut =
      (rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y zI)) ∩
        rt.eventO0 D Uset hUset A hAD hDI y xOut wOut := by
    exact rt.eventOutside_eq_eventWZO0 D Uset hUset A y hAD hDI hBA zI f xOut wOut
  have hposBD : 0 < p.prob
      ((rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y zI)) ∩
        rt.eventO0 D Uset hUset A hAD hDI y xOut wOut) := by
    rw [← hEventEqZ]
    exact hposO
  have hOsub : rt.outsideEvent D Uset hDI A y zV f xOut wOut ⊆
      rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y zI) := by
    intro ω hω
    rw [hEventEqZ] at hω
    exact (Finset.mem_inter.mp hω).1
  have hposB : 0 < p.prob
      (rt.eventW D hUset f ∩ rt.eventZ Uset y.1 (rt.zToB Uset y zI)) :=
    lt_of_lt_of_le hposO (p.prob_mono hOsub)
  have hcond := rt.phaseLaw_cond_indep_O0 B hpos hE D K Uset hUset A y u hyA huU
    hBA hnoCross hAD hDI hSR hSZ hRZ hpart zI a f xOut wOut hposBD hposB
  have htheta_eq : rt.theta B hpos hE D K hUset y f (rt.zToB Uset y zI) a =
      rt.theta B hpos hE D K hUset y f zV a := by
    rw [hzEq]
  have hcondO : LeafCondition.condProb p
      (rt.outsideEvent D Uset hDI A y zV f xOut wOut) (rt.eventXy y a) =
      rt.theta B hpos hE D K hUset y f zV a := by
    rw [← hEventEqZ, htheta_eq] at hcond
    exact hcond
  have hFirst := rt.phaseLaw_cond_indep_outside B hpos hE D hDI K
    (A.image Subtype.val) hAD hCI y hvC A1 hyA1 hCmem hH1 hH2 hnoCross1
    a x1 hx1
    (rt.xOutFull D Uset A y hDI zI xOut)
    (rt.wOutFull A Uset f wOut)
  have hnu_eq : p.prob (rt.eventXy y a) = B.nu a :=
    rt.nu_eq_marginal_of_mem_Gamma B hpos hE D K h hUset y hyB τ f a zV hGamma
  have hneO : p.prob (rt.outsideEvent D Uset hDI A y zV f xOut wOut) ≠ 0 :=
    ne_of_gt hposO
  have hJO : p.prob (rt.outsideEvent D Uset hDI A y zV f xOut wOut ∩ rt.eventXy y a) =
      p.prob (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
        rt.theta B hpos hE D K hUset y f zV a := by
    have hc := hcondO
    unfold LeafCondition.condProb at hc
    rw [div_eq_iff hneO] at hc
    rw [hc, mul_comm]
  have hcross :
      p.prob (rt.eventS1 y A1 x1 ∩
          rt.outsideEvent D Uset hDI A y zV f xOut wOut) * B.nu a =
        p.prob (rt.eventS1 y A1 x1) *
          p.prob (rt.outsideEvent D Uset hDI A y zV f xOut wOut) *
          rt.theta B hpos hE D K hUset y f zV a := by
    rw [mul_assoc, ← hJO, ← hnu_eq]
    exact hFirst
  have hnu_pos : 0 < B.nu a := B.nu_pos hNr hn a
  rw [eq_div_iff (ne_of_gt hnu_pos)]
  exact hcross

end LeafRootedTree

end LeafCondition
