import LeafCondition.PhaseGeometry
import LeafCondition.PhaseAcceptance
import Mathlib

/-!
# Component factorization of the phase law

The inner graph `T[I]` splits over the components of `T[I \ D]` once the
values on `D` are fixed.  This file starts the pointwise factorization of the
inner tree-homomorphism weight over those components.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

lemma condExpect_congr {α : Type*} [Fintype α] [DecidableEq α] (p : FinProb α) (s : Finset α)
    (f g : α → ℝ) (h : ∀ a ∈ s, f a = g a) :
    p.condExpect s f = p.condExpect s g := by
  unfold FinProb.condExpect
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a ha]

lemma prod_eq_mul_mul_of_eq_one_except_two {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) {a b : α} (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → f x = 1) :
    (∏ x, f x) = f a * f b := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne f a]
  let b' : {x : α // x ≠ a} := ⟨b, Ne.symm hab⟩
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun x : {x : α // x ≠ a} => f x.1) b']
  have hrest : (∏ x : {x : {x : α // x ≠ a} // x ≠ b'}, f x.1.1) = 1 := by
    apply Finset.prod_eq_one
    intro x _
    apply h
    · exact x.1.2
    · intro hxb
      apply x.2
      apply Subtype.ext
      exact hxb
  rw [hrest, mul_one]

lemma weighted_union_le {α : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A B : Finset α) :
    ∑ x ∈ A ∪ B, w x ≤ ∑ x ∈ A, w x + ∑ x ∈ B, w x := by
  have hdisj : Disjoint A (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hxBA
    exact (Finset.mem_sdiff.mp hxBA).2 hxA
  have hunion : A ∪ (B \ A) = A ∪ B := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← hunion, Finset.sum_union hdisj]
  have hsub : (∑ x ∈ B \ A, w x) ≤ ∑ x ∈ B, w x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.sdiff_subset
    · intro x _ _
      exact hw x
  linarith

lemma weighted_biUnion_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : Finset ι) (E : ι → Finset α) :
    ∑ x ∈ s.biUnion E, w x ≤ ∑ i ∈ s, ∑ x ∈ E i, w x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.biUnion_insert]
      calc
        ∑ x ∈ E a ∪ t.biUnion E, w x
            ≤ ∑ x ∈ E a, w x + ∑ x ∈ t.biUnion E, w x :=
              weighted_union_le w hw (E a) (t.biUnion E)
        _ ≤ ∑ x ∈ E a, w x + ∑ i ∈ t, ∑ x ∈ E i, w x :=
              add_le_add_right ih _
        _ = ∑ i ∈ insert a t, ∑ x ∈ E i, w x := by
              rw [Finset.sum_insert ha]

namespace FinProb

lemma pi_prob_two {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : ∀ i, FinProb (X i)) {i j : ι} (hij : i ≠ j)
    (gi : X i) (gj : X j) :
    (FinProb.pi p).prob (Finset.univ.filter (fun z : (k : ι) → X k =>
      z i = gi ∧ z j = gj)) = (p i).mass gi * (p j).mass gj := by
  classical
  let f : (k : ι) → X k → ℝ := fun k x =>
    if h : k = i then
      (if (h.symm ▸ x) = gi then 1 else 0) * (p k).mass x
    else if h2 : k = j then
      (if (h2.symm ▸ x) = gj then 1 else 0) * (p k).mass x
    else (p k).mass x
  have hpoint : ∀ z : (k : ι) → X k,
      (if z i = gi ∧ z j = gj then ∏ k, (p k).mass (z k) else 0) =
        ∏ k, f k (z k) := by
    intro z
    have hi : (∏ k, f k (z k)) =
        f i (z i) * ∏ k : {k // k ≠ i}, f k.1 (z k.1) :=
      Fintype.prod_eq_mul_prod_subtype_ne (f := fun k => f k (z k)) i
    have hj : (∏ k : {k // k ≠ i}, f k.1 (z k.1)) =
        f j (z j) * ∏ k : {k : {k // k ≠ i} // k ≠ ⟨j, hij.symm⟩},
          f k.1.1 (z k.1.1) :=
      Fintype.prod_eq_mul_prod_subtype_ne
        (f := fun k : {k // k ≠ i} => f k.1 (z k.1)) ⟨j, hij.symm⟩
    have pi : (∏ k, (p k).mass (z k)) =
        (p i).mass (z i) * ∏ k : {k // k ≠ i}, (p k.1).mass (z k.1) :=
      Fintype.prod_eq_mul_prod_subtype_ne (f := fun k => (p k).mass (z k)) i
    have pj : (∏ k : {k // k ≠ i}, (p k.1).mass (z k.1)) =
        (p j).mass (z j) * ∏ k : {k : {k // k ≠ i} // k ≠ ⟨j, hij.symm⟩},
          (p k.1.1).mass (z k.1.1) :=
      Fintype.prod_eq_mul_prod_subtype_ne
        (f := fun k : {k // k ≠ i} => (p k.1).mass (z k.1)) ⟨j, hij.symm⟩
    rw [hi, hj, pi, pj]
    have hfj : f j (z j) = (if z j = gj then 1 else 0) * (p j).mass (z j) := by
      simp [f, hij.symm]
    have hfi : f i (z i) = (if z i = gi then 1 else 0) * (p i).mass (z i) := by
      simp [f]
    have hrem : (∏ k : {k : {k // k ≠ i} // k ≠ ⟨j, hij.symm⟩},
        f k.1.1 (z k.1.1)) =
        ∏ k : {k : {k // k ≠ i} // k ≠ ⟨j, hij.symm⟩},
          (p k.1.1).mass (z k.1.1) := by
      apply Finset.prod_congr rfl
      intro k _
      have hki : k.1.1 ≠ i := k.1.2
      have hkj : k.1.1 ≠ j := by
        intro h
        exact k.2 (Subtype.ext h)
      simp [f, hki, hkj]
    rw [hfi, hfj, hrem]
    by_cases hgi : z i = gi <;> by_cases hgj : z j = gj <;> simp [hgi, hgj]
  rw [FinProb.prob, Finset.sum_filter]
  simp only [FinProb.pi_apply]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  let g : (k : ι) → ℝ := fun k => ∑ x : X k, f k x
  have hgi : g i = (p i).mass gi := by
    simp only [g]
    simp [f, Finset.sum_ite_eq']
  have hgj : g j = (p j).mass gj := by
    simp only [g]
    simp [f, hij.symm, Finset.sum_ite_eq']
  have hother : ∀ k, k ≠ i → k ≠ j → g k = 1 := by
    intro k hki hkj
    simp only [g]
    have hfk : ∀ x : X k, f k x = (p k).mass x := by
      intro x
      simp [f, hki, hkj]
    simp_rw [hfk]
    exact (p k).sum_mass
  rw [prod_eq_mul_mul_of_eq_one_except_two (a := i) (b := j) g hij hother, hgi, hgj]

end FinProb

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-! ### Vertex partition -/

lemma mem_inner_partition {D : Finset V} (hD : D ⊆ rt.I) {z : ↥rt.I} :
    z ∈ rt.imageInI D ∨ ∃ J : ↥(rt.components D), z ∈ rt.imageInI J.1 := by
  classical
  by_cases hzD : z.1 ∈ D
  · left
    rw [rt.mem_imageInI]
    exact hzD
  · right
    have hzID : z.1 ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨z.2, hzD⟩
    obtain ⟨J, hJ, hzJ⟩ := rt.exists_component_mem hzID
    exact ⟨⟨J, hJ⟩, by rw [rt.mem_imageInI]; exact hzJ⟩

lemma disjoint_imageInI_D_component {D : Finset V} (hD : D ⊆ rt.I)
    {J : Finset V} (hJ : J ∈ rt.components D) :
    Disjoint (rt.imageInI D) (rt.imageInI J) := by
  classical
  rw [Finset.disjoint_left]
  intro z hzD hzJ
  rw [rt.mem_imageInI] at hzD hzJ
  have hsub : J ⊆ rt.I \ D := rt.component_subset_I_sdiff hJ
  exact (Finset.mem_sdiff.mp (hsub hzJ)).2 hzD

lemma disjoint_imageInI_components {D : Finset V}
    {J1 J2 : Finset V} (h1 : J1 ∈ rt.components D) (h2 : J2 ∈ rt.components D)
    (hne : J1 ≠ J2) :
    Disjoint (rt.imageInI J1) (rt.imageInI J2) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [rt.mem_imageInI] at hz1 hz2
  exact hne (rt.component_eq_of_mem_inter h1 h2 hz1 hz2)

lemma union_imageInI_D_components {D : Finset V} (hD : D ⊆ rt.I) :
    rt.imageInI D ∪ (rt.components D).biUnion (fun J => rt.imageInI J) = Finset.univ := by
  classical
  ext z
  constructor
  · intro _; exact Finset.mem_univ z
  · intro _
    rcases rt.mem_inner_partition hD (z := z) with hzD | ⟨J, hzJ⟩
    · rw [Finset.mem_union]
      exact Or.inl hzD
    · rw [Finset.mem_union]
      exact Or.inr (Finset.mem_biUnion.mpr ⟨J.1, J.2, hzJ⟩)

lemma prod_univ_imageInI (w : ↥rt.I → ℝ) {D : Finset V} (hD : D ⊆ rt.I) :
    (∏ z : ↥rt.I, w z) =
      (∏ z ∈ rt.imageInI D, w z) *
        ∏ J : ↥(rt.components D), ∏ z ∈ rt.imageInI J.1, w z := by
  classical
  have hUnion := rt.union_imageInI_D_components hD
  have hDisjD : Disjoint (rt.imageInI D)
      ((rt.components D).biUnion (fun J => rt.imageInI J)) := by
    rw [Finset.disjoint_left]
    intro z hzD hzU
    rw [Finset.mem_biUnion] at hzU
    rcases hzU with ⟨J, hJ, hzJ⟩
    exact (Finset.disjoint_left.mp (rt.disjoint_imageInI_D_component hD hJ)) hzD hzJ
  have hPairwise : (↑(rt.components D) : Set (Finset V)).PairwiseDisjoint
      (fun J => rt.imageInI J) := by
    intro J1 hJ1 J2 hJ2 hne
    exact rt.disjoint_imageInI_components hJ1 hJ2 hne
  rw [← hUnion, Finset.prod_union hDisjD, Finset.prod_biUnion hPairwise]
  congr 1
  exact (Finset.prod_coe_sort (rt.components D)
    (fun J => ∏ z ∈ rt.imageInI J, w z)).symm

/-! ### Class-homomorphism factorization -/

def innerColorD (B : BipartiteHost U) (D : Finset V) (f : ↥rt.I → U) : Prop :=
  ∀ z ∈ rt.imageInI D, B.colour (f z) = rt.colour z.1

def innerAdjD (B : BipartiteHost U) (D : Finset V) (f : ↥rt.I → U) : Prop :=
  ∀ u v, u ∈ rt.imageInI D → v ∈ rt.imageInI D →
    (innerGraph rt).Adj u v → B.G.Adj (f u) (f v)

def innerColorJ (B : BipartiteHost U) (J : Finset V) (f : ↥rt.I → U) : Prop :=
  ∀ z ∈ rt.imageInI J, B.colour (f z) = rt.colour z.1

def innerAdjJ (B : BipartiteHost U) (J : Finset V) (f : ↥rt.I → U) : Prop :=
  ∀ u v, (u ∈ rt.imageInI J ∨ v ∈ rt.imageInI J) →
    (innerGraph rt).Adj u v → B.G.Adj (f u) (f v)

lemma isClassHom_inner_iff (B : BipartiteHost U) {D : Finset V} (hD : D ⊆ rt.I)
    (f : ↥rt.I → U) :
    IsClassHom (innerGraph rt) (fun z : ↥rt.I => rt.colour z.1) B f ↔
      rt.innerColorD B D f ∧ rt.innerAdjD B D f ∧
        ∀ J : ↥(rt.components D), rt.innerColorJ B J.1 f ∧ rt.innerAdjJ B J.1 f := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro z _
      exact h.1 z
    · intro u v _ _ huv
      exact h.2 huv
    · intro J
      refine ⟨?_, ?_⟩
      · intro z _
        exact h.1 z
      · intro u v _ huv
        exact h.2 huv
  · rintro ⟨hcolD, hadjD, hJ⟩
    constructor
    · intro z
      rcases rt.mem_inner_partition hD (z := z) with hzD | ⟨J, hzJ⟩
      · exact hcolD z hzD
      · exact (hJ J).1 z hzJ
    · intro u v huv
      by_cases huD : u ∈ rt.imageInI D
      · by_cases hvD : v ∈ rt.imageInI D
        · exact hadjD u v huD hvD huv
        · rcases rt.mem_inner_partition hD (z := v) with hvD' | ⟨J, hvJ⟩
          · exact (hvD hvD').elim
          · exact (hJ J).2 u v (Or.inr hvJ) huv
      · rcases rt.mem_inner_partition hD (z := u) with huD' | ⟨J, huJ⟩
        · exact (huD huD').elim
        · exact (hJ J).2 u v (Or.inl huJ) huv

/-! ### Pointwise factorization of the inner tree-homomorphism weight -/

noncomputable def innerWeight (B : BipartiteHost U) (f : ↥rt.I → U) (z : ↥rt.I) : ℝ :=
  (deg B.G (f z) : ℝ) ^ ((1 : ℤ) - (deg (innerGraph rt) z : ℤ))

noncomputable def innerMassD (B : BipartiteHost U) (D : Finset V) (f : ↥rt.I → U) : ℝ :=
  if rt.innerColorD B D f ∧ rt.innerAdjD B D f then
    ∏ z ∈ rt.imageInI D, rt.innerWeight B f z
  else 0

noncomputable def innerMassJ (B : BipartiteHost U) (J : Finset V) (f : ↥rt.I → U) : ℝ :=
  if rt.innerColorJ B J f ∧ rt.innerAdjJ B J f then
    ∏ z ∈ rt.imageInI J, rt.innerWeight B f z
  else 0

lemma treeHomMass_inner_eq_prod (B : BipartiteHost U) {D : Finset V} (hD : D ⊆ rt.I)
    (f : ↥rt.I → U) :
    treeHomMass (innerGraph rt) (fun z : ↥rt.I => rt.colour z.1) B f =
      rt.innerMassD B D f * ∏ J : ↥(rt.components D), rt.innerMassJ B J.1 f := by
  classical
  by_cases hClass : IsClassHom (innerGraph rt) (fun z : ↥rt.I => rt.colour z.1) B f
  · have hcond := (rt.isClassHom_inner_iff B hD f).mp hClass
    rcases hcond with ⟨hcolD, hadjD, hJ⟩
    have hDmass : rt.innerMassD B D f =
        ∏ z ∈ rt.imageInI D, rt.innerWeight B f z := by
      unfold innerMassD
      rw [if_pos (show rt.innerColorD B D f ∧ rt.innerAdjD B D f from ⟨hcolD, hadjD⟩)]
    have hJmass : ∀ J : ↥(rt.components D),
        rt.innerMassJ B J.1 f = ∏ z ∈ rt.imageInI J.1, rt.innerWeight B f z := by
      intro J
      unfold innerMassJ
      rw [if_pos (hJ J)]
    unfold treeHomMass
    rw [if_pos hClass]
    unfold rawWeight
    rw [hDmass]
    have hprod : (∏ J : ↥(rt.components D), rt.innerMassJ B J.1 f) =
        ∏ J : ↥(rt.components D), ∏ z ∈ rt.imageInI J.1, rt.innerWeight B f z := by
      apply Finset.prod_congr
      rfl
      intro J _
      exact hJmass J
    rw [hprod]
    exact rt.prod_univ_imageInI (rt.innerWeight B f) hD
  · unfold treeHomMass
    rw [if_neg hClass]
    have hnotcond : ¬(rt.innerColorD B D f ∧ rt.innerAdjD B D f ∧
        ∀ J : ↥(rt.components D), rt.innerColorJ B J.1 f ∧ rt.innerAdjJ B J.1 f) := by
      intro hc
      exact hClass ((rt.isClassHom_inner_iff B hD f).mpr hc)
    by_cases hDc : rt.innerColorD B D f ∧ rt.innerAdjD B D f
    · have hex : ∃ J : ↥(rt.components D),
          ¬(rt.innerColorJ B J.1 f ∧ rt.innerAdjJ B J.1 f) := by
        by_contra h
        push_neg at h
        exact hnotcond ⟨hDc.1, hDc.2, h⟩
      rcases hex with ⟨J, hJnot⟩
      have hz : rt.innerMassJ B J.1 f = 0 := by
        unfold innerMassJ
        rw [if_neg hJnot]
      have hprod : (∏ J : ↥(rt.components D), rt.innerMassJ B J.1 f) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ J) hz
      rw [hprod, mul_zero]
    · have hz : rt.innerMassD B D f = 0 := by
        unfold innerMassD
        rw [if_neg hDc]
      rw [hz, zero_mul]

/-! ### Factorization of the phase mass -/

noncomputable def phaseFactorD (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) : ℝ :=
  (rt.innerMassD B D x / (ecard B.G : ℝ)) *
    ∏ r : ↥(rt.Rset D),
      (rt.blockDist B hpos D K x (Sum.inr r)).mass
        ((LeafCondition.blockEquiv (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)) w (Sum.inr r))

noncomputable def phaseLocalJ (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (J : ↥(rt.components D)) (x : ↥rt.I → U) (w : ↥rt.R → U) : ℝ :=
  rt.innerMassJ B J.1 x *
    (rt.blockDist B hpos D K x (Sum.inl J)).mass
      ((LeafCondition.blockEquiv (rt.rootBlockIndex D) (rt.exists_unique_rootBlock D)) w (Sum.inl J))

lemma phaseMass_factor (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (hD : D ⊆ rt.I) (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.innerPhaseLaw B hpos hE D K).mass (x, w) =
      rt.phaseFactorD B hpos D K x w *
        ∏ J : ↥(rt.components D), rt.phaseLocalJ B hpos D K J x w := by
  classical
  have hInner : (rt.innerLaw B hpos hE).mass x =
      (rt.innerMassD B D x * ∏ J : ↥(rt.components D), rt.innerMassJ B J.1 x) /
        (ecard B.G : ℝ) := by
    change (treeHomMass (innerGraph rt) (fun z : ↥rt.I => rt.colour z.1) B x) /
        (ecard B.G : ℝ) = _
    rw [rt.treeHomMass_inner_eq_prod B hD x]
  have hEne : (ecard B.G : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hE)
  unfold innerPhaseLaw
  rw [rt.phaseLaw_mass, hInner, rt.rootLaw_mass, Fintype.prod_sum_type]
  unfold phaseFactorD phaseLocalJ
  rw [Finset.prod_mul_distrib]
  field_simp [hEne]

/-! ### Fibres of the retained coordinates -/

noncomputable def phaseFiber (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω => rt.phaseCoords D hDI ω = l)

noncomputable def innerFiber (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (↥rt.I → U) :=
  Finset.univ.filter (fun x => ∀ d : ↥D, x ⟨d.1, hDI d.2⟩ = l (Sum.inl d))

noncomputable def rootFiber (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (↥rt.R → U) :=
  Finset.univ.filter (fun w => ∀ r : ↥(rt.Rset (rt.I \ D)),
    w ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩ = l (Sum.inr r))

lemma mem_phaseFiber {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U} :
    ω ∈ rt.phaseFiber D hDI l ↔ rt.phaseCoords D hDI ω = l := by
  simp [phaseFiber]

lemma phaseFiber_eq_product (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :
    rt.phaseFiber D hDI l = rt.innerFiber D hDI l ×ˢ rt.rootFiber D hDI l := by
  ext ⟨x, w⟩
  simp only [phaseFiber, innerFiber, rootFiber, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_product]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro d
      exact congrFun h (Sum.inl d)
    · intro r
      exact congrFun h (Sum.inr r)
  · rintro ⟨hx, hw⟩
    funext s
    cases s with
    | inl d => exact hx d
    | inr r => exact hw r

lemma sum_phaseFiber (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (f : rt.Sample U → ℝ) :
    (∑ ω ∈ rt.phaseFiber D hDI l, f ω) =
      ∑ x ∈ rt.innerFiber D hDI l, ∑ w ∈ rt.rootFiber D hDI l, f (x, w) := by
  rw [rt.phaseFiber_eq_product, Finset.sum_product]

/-! ### The vertex partition equivalence -/

noncomputable def innerPartIdx (D : Finset V) (z : ↥rt.I) :
    ↥D ⊕ (Σ J : ↥(rt.components D), ↥J.1) := by
  classical
  by_cases hzD : z.1 ∈ D
  · exact Sum.inl ⟨z.1, hzD⟩
  · let hzID : z.1 ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨z.2, hzD⟩
    let h := rt.exists_component_mem hzID
    let J : Finset V := Classical.choose h
    let hJ : J ∈ rt.components D ∧ z.1 ∈ J := Classical.choose_spec h
    exact Sum.inr ⟨⟨J, hJ.1⟩, ⟨z.1, hJ.2⟩⟩

noncomputable def innerPartInv (D : Finset V) (hDI : D ⊆ rt.I) :
    (↥D ⊕ (Σ J : ↥(rt.components D), ↥J.1)) → ↥rt.I
  | Sum.inl d => ⟨d.1, hDI d.2⟩
  | Sum.inr ⟨J, zJ⟩ => ⟨zJ.1, rt.component_subset_I J.2 zJ.2⟩

lemma innerPartIdx_inv (D : Finset V) (hDI : D ⊆ rt.I) (z : ↥rt.I) :
    rt.innerPartInv D hDI (rt.innerPartIdx D z) = z := by
  classical
  by_cases hzD : z.1 ∈ D
  · simp [innerPartIdx, innerPartInv, hzD]
  · simp [innerPartIdx, innerPartInv, hzD]

lemma innerPartIdx_of_mem_component {D : Finset V} {z : ↥rt.I}
    {J : Finset V} (hJ : J ∈ rt.components D) (hzJ : z.1 ∈ J) :
    rt.innerPartIdx D z = Sum.inr ⟨⟨J, hJ⟩, ⟨z.1, hzJ⟩⟩ := by
  classical
  have hnotD : z.1 ∉ D := by
    have hsub := rt.component_subset_I_sdiff hJ
    exact (Finset.mem_sdiff.mp (hsub hzJ)).2
  unfold innerPartIdx
  rw [dif_neg hnotD]
  let hzID : z.1 ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨z.2, hnotD⟩
  let h := rt.exists_component_mem hzID
  let J' : Finset V := Classical.choose h
  let hJ' : J' ∈ rt.components D ∧ z.1 ∈ J' := Classical.choose_spec h
  have hEq : J' = J := rt.component_eq_of_mem_inter hJ'.1 hJ hJ'.2 hzJ
  subst hEq
  rfl

lemma innerPartIdx_inv_idx (D : Finset V) (hDI : D ⊆ rt.I)
    (idx : ↥D ⊕ (Σ J : ↥(rt.components D), ↥J.1)) :
    rt.innerPartIdx D (rt.innerPartInv D hDI idx) = idx := by
  classical
  rcases idx with d | ⟨J, zJ⟩
  · have hdD : d.1 ∈ D := d.2
    simp [innerPartIdx, innerPartInv, hdD]
  · let zI : ↥rt.I := ⟨zJ.1, rt.component_subset_I J.2 zJ.2⟩
    have hzJ : zJ.1 ∈ J.1 := zJ.2
    have hEq := rt.innerPartIdx_of_mem_component (D := D) (z := zI) J.2 hzJ
    change rt.innerPartIdx D zI = Sum.inr ⟨J, zJ⟩
    rw [hEq]

noncomputable def innerPartEquiv (D : Finset V) (hDI : D ⊆ rt.I) :
    ↥rt.I ≃ (↥D ⊕ (Σ J : ↥(rt.components D), ↥J.1)) where
  toFun := rt.innerPartIdx D
  invFun := rt.innerPartInv D hDI
  left_inv := rt.innerPartIdx_inv D hDI
  right_inv := rt.innerPartIdx_inv_idx D hDI

noncomputable def innerFunEquiv (D : Finset V) (hDI : D ⊆ rt.I) :
    (↥rt.I → U) ≃
      (↥D → U) × ((J : ↥(rt.components D)) → (↥J.1 → U)) := by
  let e1 : (↥rt.I → U) ≃
      ((↥D ⊕ (Σ J : ↥(rt.components D), ↥J.1)) → U) :=
    Equiv.arrowCongr (rt.innerPartEquiv D hDI) (Equiv.refl U)
  let e2 : ((↥D ⊕ (Σ J : ↥(rt.components D), ↥J.1)) → U) ≃
      (↥D → U) × ((Σ J : ↥(rt.components D), ↥J.1) → U) :=
    Equiv.sumArrowEquivProdArrow (↥D) (Σ J : ↥(rt.components D), ↥J.1) U
  let e3 : ((Σ J : ↥(rt.components D), ↥J.1) → U) ≃
      ((J : ↥(rt.components D)) → (↥J.1 → U)) :=
    Equiv.piCurry (fun _ _ => U)
  exact e1.trans (e2.trans (Equiv.prodCongr (Equiv.refl _) e3))

lemma innerFunEquiv_fst (D : Finset V) (hDI : D ⊆ rt.I) (x : ↥rt.I → U) (d : ↥D) :
    (rt.innerFunEquiv D hDI x).1 d = x ⟨d.1, hDI d.2⟩ := by
  simp [innerFunEquiv, innerPartEquiv, innerPartInv]

lemma innerFunEquiv_snd (D : Finset V) (hDI : D ⊆ rt.I) (x : ↥rt.I → U)
    (J : ↥(rt.components D)) (z : ↥J.1) :
    (rt.innerFunEquiv D hDI x).2 J z =
      x ⟨z.1, rt.component_subset_I J.2 z.2⟩ := by
  unfold innerFunEquiv innerPartEquiv innerPartInv
  rfl

lemma mem_innerFiber_iff_fst (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U) :
    x ∈ rt.innerFiber D hDI l ↔
      (rt.innerFunEquiv D hDI x).1 = (fun d : ↥D => l (Sum.inl d)) := by
  constructor
  · intro h
    funext d
    rw [rt.innerFunEquiv_fst]
    exact (Finset.mem_filter.mp h).2 d
  · intro h
    rw [innerFiber, Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    intro d
    have hd := congrFun h d
    rw [rt.innerFunEquiv_fst] at hd
    exact hd

lemma sum_innerFiber_prod (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (F : (J : ↥(rt.components D)) → (↥J.1 → U) → ℝ) :
    (∑ x ∈ rt.innerFiber D hDI l,
        ∏ J : ↥(rt.components D), F J ((rt.innerFunEquiv D hDI x).2 J)) =
      ∏ J : ↥(rt.components D), ∑ z : ↥J.1 → U, F J z := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J : ↥(rt.components D)) → (↥J.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  let lD : ↥D → U := fun d => l (Sum.inl d)
  let s := rt.innerFiber D hDI l
  let t : Finset ((J : ↥(rt.components D)) → (↥J.1 → U)) := Finset.univ
  have hsum : (∑ x ∈ s, ∏ J, F J ((e x).2 J)) =
      ∑ z ∈ t, ∏ J, F J (z J) := by
    refine Finset.sum_bij (fun x _ => (e x).2) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_univ _
    · intro x1 hx1 x2 hx2 h
      have hfst1 : (e x1).1 = lD := (rt.mem_innerFiber_iff_fst D hDI l x1).mp hx1
      have hfst2 : (e x2).1 = lD := (rt.mem_innerFiber_iff_fst D hDI l x2).mp hx2
      have heq : e x1 = e x2 := by
        rw [Prod.ext_iff]
        exact ⟨by rw [hfst1, hfst2], h⟩
      exact e.injective heq
    · intro z hz
      let a := e.symm (lD, z)
      have he : e a = (lD, z) := e.apply_symm_apply (lD, z)
      have ha : a ∈ s := by
        apply (rt.mem_innerFiber_iff_fst D hDI l a).mpr
        rw [he]
      exact ⟨a, ha, by rw [he]⟩
    · intro x hx
      rfl
  rw [hsum]
  exact (Fintype.prod_sum (fun J z => F J z)).symm

/-! ### Root-record versions of the block lemmas -/

lemma blockEquiv_inl_eq_rootBlockFunEquiv_restrictW
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (w : ↥rt.R → U) :
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) w (Sum.inl ⟨Uset, hU⟩) =
      rt.rootBlockFunEquiv (U := U) Uset (rt.restrictW w Uset) := by
  classical
  ext r
  rw [LeafCondition.blockEquiv_apply]
  unfold rootBlockFunEquiv rootBlockEquiv restrictW
  rw [Equiv.arrowCongr_apply]
  simp

lemma restrictW_eq_iff_blockEquiv
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (w : ↥rt.R → U) (f : ↥(rt.Rset Uset) → U) :
    rt.restrictW w Uset = f ↔
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w (Sum.inl ⟨Uset, hU⟩) =
        rt.rootBlockFunEquiv (U := U) Uset f := by
  constructor
  · intro h
    rw [rt.blockEquiv_inl_eq_rootBlockFunEquiv_restrictW D hU w, h]
  · intro h
    apply (rt.rootBlockFunEquiv (U := U) Uset).injective
    rw [← rt.blockEquiv_inl_eq_rootBlockFunEquiv_restrictW D hU w, h]

noncomputable def lRootJ (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (J : ↥(rt.components D)) :
    ↥(rt.Rset J.1) → U :=
  fun r => l (Sum.inr ⟨r.1, rt.Rset_mono (rt.component_subset_I_sdiff J.2) r.2⟩)

noncomputable def lRootBlock (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (J : ↥(rt.components D)) :
    ↥(rt.rootBlock J.1) → U :=
  rt.rootBlockFunEquiv (U := U) J.1 (rt.lRootJ D hDI l J)

lemma localW_eq_lRootJ_of_mem_rootFiber
    {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {w : ↥rt.R → U}
    (hw : w ∈ rt.rootFiber D hDI l) (J : ↥(rt.components D)) :
    rt.restrictW w J.1 = rt.lRootJ D hDI l J := by
  classical
  funext r
  have hrI : r.1 ∈ rt.Rset (rt.I \ D) :=
    rt.Rset_mono (rt.component_subset_I_sdiff J.2) r.2
  have hpred := (Finset.mem_filter.mp hw).2
  have h := hpred ⟨r.1, hrI⟩
  simpa [lRootJ, restrictW] using h

lemma acceptWeight_eq_of_rootFiber {D : Finset V}
    {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ}
    {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {x : ↥rt.I → U} {w1 w2 : ↥rt.R → U}
    (hw1 : w1 ∈ rt.rootFiber D hDI l) (hw2 : w2 ∈ rt.rootFiber D hDI l) :
    rt.acceptWeight D h (x, w1) = rt.acceptWeight D h (x, w2) := by
  classical
  unfold acceptWeight
  apply Finset.prod_congr rfl
  intro J _
  have hX : rt.localX J.2 (x, w1) = rt.localX J.2 (x, w2) := rfl
  have hB : rt.localB J.1 (x, w1) = rt.localB J.1 (x, w2) := rfl
  have hW : rt.localW J.1 (x, w1) = rt.localW J.1 (x, w2) := by
    change rt.restrictW w1 J.1 = rt.restrictW w2 J.1
    rw [rt.localW_eq_lRootJ_of_mem_rootFiber hw1 J,
      rt.localW_eq_lRootJ_of_mem_rootFiber hw2 J]
  rw [hX, hW, hB]

lemma mem_rootFiber_iff_localW
    (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (w : ↥rt.R → U) :
    w ∈ rt.rootFiber D hDI l ↔
      ∀ J : ↥(rt.components D), rt.restrictW w J.1 = rt.lRootJ D hDI l J := by
  constructor
  · intro hw J
    exact rt.localW_eq_lRootJ_of_mem_rootFiber hw J
  · intro h
    rw [rootFiber, Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    intro r
    have hr' : r.1 ∈ (rt.components D).biUnion (fun J => rt.Rset J) := by
      rw [← rt.Rset_sdiff_eq_biUnion_components D]
      exact r.2
    obtain ⟨J, hJ, hrJ⟩ := Finset.mem_biUnion.mp hr'
    have hlocal := congrFun (h ⟨J, hJ⟩) ⟨r.1, hrJ⟩
    simpa [restrictW, lRootJ] using hlocal

lemma mem_rootFiber_iff_block
    (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (w : ↥rt.R → U) :
    w ∈ rt.rootFiber D hDI l ↔
      ∀ J : ↥(rt.components D),
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w (Sum.inl J) =
          rt.lRootBlock D hDI l J := by
  constructor
  · intro hw J
    rw [rt.blockEquiv_inl_eq_rootBlockFunEquiv_restrictW D J.2 w]
    change (rt.rootBlockFunEquiv (U := U) J.1) (rt.restrictW w J.1) =
      (rt.rootBlockFunEquiv (U := U) J.1) (rt.lRootJ D hDI l J)
    rw [(rt.mem_rootFiber_iff_localW D hDI l w).mp hw J]
  · intro h
    apply (rt.mem_rootFiber_iff_localW D hDI l w).mpr
    intro J
    apply (rt.restrictW_eq_iff_blockEquiv D J.2 w (rt.lRootJ D hDI l J)).mpr
    simpa [lRootBlock] using h J

noncomputable def rootBlockFamily (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (z : (r : ↥(rt.Rset D)) → (↥(rt.rootBlockIndex D (Sum.inr r)) → U)) :
    ∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U
  | Sum.inl J => rt.lRootBlock D hDI l J
  | Sum.inr r => z r

noncomputable def rootDBlocks (D : Finset V) (w : ↥rt.R → U) :
    (r : ↥(rt.Rset D)) → (↥(rt.rootBlockIndex D (Sum.inr r)) → U) :=
  fun r => (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)) w (Sum.inr r)

lemma rootBlockFamily_rootDBlocks (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (w : ↥rt.R → U)
    (hw : w ∈ rt.rootFiber D hDI l) :
    rt.rootBlockFamily D hDI l (rt.rootDBlocks D w) =
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) w := by
  funext b
  cases b with
  | inl J =>
      exact ((rt.mem_rootFiber_iff_block D hDI l w).mp hw J).symm
  | inr r => rfl

lemma rootDBlocks_rootBlockFamily (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (z : (r : ↥(rt.Rset D)) → (↥(rt.rootBlockIndex D (Sum.inr r)) → U)) :
    rt.rootDBlocks D
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)).symm (rt.rootBlockFamily D hDI l z)) = z := by
  funext r
  change (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D))
    ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm (rt.rootBlockFamily D hDI l z)) (Sum.inr r) = z r
  rw [Equiv.apply_symm_apply]
  rfl

noncomputable def rootSingleton (D : Finset V) (r : ↥(rt.Rset D)) :
    ↥(rt.rootBlockIndex D (Sum.inr r)) :=
  ⟨⟨r.1, rt.Rset_subset_R D r.2⟩,
    (rt.mem_rootBlockIndex_inr D r ⟨r.1, rt.Rset_subset_R D r.2⟩).mpr rfl⟩

noncomputable def constBlock (D : Finset V) (r : ↥(rt.Rset D)) (a : U) :
    ↥(rt.rootBlockIndex D (Sum.inr r)) → U := fun _ => a

lemma rootParent_mem_of_mem_Rset {D : Finset V} {r : ↥rt.R}
    (hr : r.1 ∈ rt.Rset D) :
    (rt.rootParent r).1 ∈ D := by
  obtain ⟨hR, v, hvD, hvr⟩ := rt.mem_Rset.mp hr
  have h' : (rt.rootParent r).1 = v := by
    symm
    exact (rt.exists_unique_root_nbr r.2).choose_spec.2 v hvr.symm
  rw [h']
  exact hvD

lemma blockDist_inr_mass_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r : ↥(rt.Rset D))
    (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U) :
    (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 =
      (hostStep B hpos (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).mass
        (g0 (rt.rootSingleton D r)) := by
  classical
  let u : ↥(rt.rootBlockIndex D (Sum.inr r)) := rt.rootSingleton D r
  let e : U ≃ (↥(rt.rootBlockIndex D (Sum.inr r)) → U) :=
    { toFun := fun a => fun _ => a
      invFun := fun g => g u
      left_inv := fun a => rfl
      right_inv := fun g => by
        funext z
        have hz : z = u := by
          apply Subtype.ext
          exact (rt.mem_rootBlockIndex_inr D r z.1).mp z.2
        rw [hz] }
  have hblock : rt.blockDist B hpos D K x (Sum.inr r) =
      (hostStep B hpos (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).map e.toFun := rfl
  rw [hblock]
  change (FinProb.map (⇑e) (hostStep B hpos
      (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩)))).mass g0 =
    (hostStep B hpos (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).mass
      (g0 (rt.rootSingleton D r))
  rw [FinProb.map_equiv_mass _ e g0]
  rfl

lemma blockDist_inr_mass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r : ↥(rt.Rset D)) {κ : ℝ}
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U) :
    (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 ≤ κ / B.avgDegree := by
  rw [rt.blockDist_inr_mass_eq B hpos D K x r g0]
  exact hostStep_mass_le B hpos hNr hn _ _

noncomputable def blockSingletonEquiv (D : Finset V) (r : ↥(rt.Rset D)) :
    U ≃ (↥(rt.rootBlockIndex D (Sum.inr r)) → U) :=
  { toFun := fun a => rt.constBlock D r a
    invFun := fun g => g (rt.rootSingleton D r)
    left_inv := fun a => rfl
    right_inv := fun g => by
      funext z
      have hz : z = rt.rootSingleton D r := by
        apply Subtype.ext
        exact (rt.mem_rootBlockIndex_inr D r z.1).mp z.2
      rw [hz]
      rfl }

lemma sum_blockDist_const (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r : ↥(rt.Rset D)) :
    (∑ a : U, (rt.blockDist B hpos D K x (Sum.inr r)).mass (rt.constBlock D r a)) = 1 := by
  classical
  let e := rt.blockSingletonEquiv (U := U) D r
  have h := Fintype.sum_equiv e
    (fun a : U => (rt.blockDist B hpos D K x (Sum.inr r)).mass (rt.constBlock D r a))
    (fun g : (↥(rt.rootBlockIndex D (Sum.inr r)) → U) =>
      (rt.blockDist B hpos D K x (Sum.inr r)).mass g)
    (fun a => rfl)
  rw [h]
  exact (rt.blockDist B hpos D K x (Sum.inr r)).sum_mass

lemma phaseLaw_newRootBlock_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (r : ↥(rt.Rset D))
    (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (S : Finset (↥rt.I → U)) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 ∈ S ∧
            (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) ω.2 (Sum.inr r) = g0))
      ≤ (κ / B.avgDegree) * (rt.innerLaw B hpos hE).prob S := by
  classical
  rw [rt.phaseLaw_prob_X_and_block B hpos hE D K S (Sum.inr r) g0]
  calc
    (∑ x : ↥rt.I → U, if x ∈ S then
        (rt.innerLaw B hpos hE).mass x *
          (rt.blockDist B hpos D K x (Sum.inr r)).mass g0
      else 0)
        ≤ ∑ x : ↥rt.I → U, if x ∈ S then
            (rt.innerLaw B hpos hE).mass x * (κ / B.avgDegree) else 0 := by
          apply Finset.sum_le_sum
          intro x _
          split_ifs with hx
          · exact mul_le_mul_of_nonneg_left
              (rt.blockDist_inr_mass_le B hpos D K x r hNr hn g0)
              (FinProb.mass_nonneg _ x)
          · exact le_refl 0
    _ = (κ / B.avgDegree) * (rt.innerLaw B hpos hE).prob S := by
          rw [Finset.sum_ite_mem]
          simp only [Finset.univ_inter]
          rw [FinProb.prob, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring

lemma sum_rootFiber_eq (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (g : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) → ℝ) :
    (∑ w ∈ rt.rootFiber D hDI l,
        g ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w)) =
      ∑ z : (r : ↥(rt.Rset D)) → (↥(rt.rootBlockIndex D (Sum.inr r)) → U),
        g (rt.rootBlockFamily D hDI l z) := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  have heq : ∀ (w : ↥rt.R → U), w ∈ rt.rootFiber D hDI l →
      rt.rootBlockFamily D hDI l (rt.rootDBlocks D w) = e w :=
    fun w hw => rt.rootBlockFamily_rootDBlocks D hDI l w hw
  refine Finset.sum_bij (fun w _ => rt.rootDBlocks D w) ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_univ _
  · intro w1 hw1 w2 hw2 h
    have h1 := heq w1 hw1
    have h2 := heq w2 hw2
    have he : e w1 = e w2 := by
      rw [← h1, ← h2, h]
    exact e.injective he
  · intro z hz
    let w := e.symm (rt.rootBlockFamily D hDI l z)
    have he : e w = rt.rootBlockFamily D hDI l z := e.apply_symm_apply _
    have hw : w ∈ rt.rootFiber D hDI l := by
      apply (rt.mem_rootFiber_iff_block D hDI l w).mpr
      intro J
      rw [he]
      rfl
    have hD : rt.rootDBlocks D w = z := by
      funext r
      change (e w) (Sum.inr r) = z r
      rw [he]
      rfl
    exact ⟨w, hw, hD⟩
  · intro w hw
    exact congrArg g (heq w hw).symm

lemma phaseFactorD_eq_rootDBlocks (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    rt.phaseFactorD B hpos D K x w =
      (rt.innerMassD B D x / (ecard B.G : ℝ)) *
        ∏ r : ↥(rt.Rset D),
          (rt.blockDist B hpos D K x (Sum.inr r)).mass (rt.rootDBlocks D w r) := by
  rfl

lemma phaseLocalJ_eq_of_mem_rootFiber (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (w : ↥rt.R → U)
    (hw : w ∈ rt.rootFiber D hDI l) (J : ↥(rt.components D)) (x : ↥rt.I → U) :
    rt.phaseLocalJ B hpos D K J x w =
      rt.innerMassJ B J.1 x *
        (rt.blockDist B hpos D K x (Sum.inl J)).mass (rt.lRootBlock D hDI l J) := by
  unfold phaseLocalJ
  rw [(rt.mem_rootFiber_iff_block D hDI l w).mp hw J]

lemma sum_rootD_product (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (∑ z : (r : ↥(rt.Rset D)) → (↥(rt.rootBlockIndex D (Sum.inr r)) → U),
      ∏ r : ↥(rt.Rset D),
        (rt.blockDist B hpos D K x (Sum.inr r)).mass (z r)) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun r (zr : ↥(rt.rootBlockIndex D (Sum.inr r)) → U) =>
    (rt.blockDist B hpos D K x (Sum.inr r)).mass zr)]
  apply Finset.prod_eq_one
  intro r _
  exact (rt.blockDist B hpos D K x (Sum.inr r)).sum_mass

lemma adj_endpoint_mem_Bset {J : Finset V} {u v : ↥rt.I}
    (huv : (innerGraph rt).Adj u v) (hu : u.1 ∈ J) (hv : v.1 ∉ J) :
    v.1 ∈ rt.Bset J := by
  rw [rt.mem_Bset]
  refine ⟨v.2, hv, ?_⟩
  exact ⟨u.1, hu, by simpa [innerGraph] using huv⟩

lemma innerMassJ_eq_of_eq_on (B : BipartiteHost U) {J : Finset V}
    {f g : ↥rt.I → U}
    (hJ : ∀ z : ↥rt.I, z.1 ∈ J → f z = g z)
    (hB : ∀ z : ↥rt.I, z.1 ∈ rt.Bset J → f z = g z) :
    rt.innerMassJ B J f = rt.innerMassJ B J g := by
  classical
  have hcol : rt.innerColorJ B J f ↔ rt.innerColorJ B J g := by
    constructor
    · intro h z hz
      have hfz : f z = g z := hJ z (rt.mem_imageInI.mp hz)
      rw [← hfz]
      exact h z hz
    · intro h z hz
      have hfz : f z = g z := hJ z (rt.mem_imageInI.mp hz)
      rw [hfz]
      exact h z hz
  have hpoint : ∀ {u v : ↥rt.I},
      (u ∈ rt.imageInI J ∨ v ∈ rt.imageInI J) →
      (innerGraph rt).Adj u v → f u = g u ∧ f v = g v := by
    intro u v huv hadj
    have hu_eq : f u = g u := by
      by_cases huJ : u.1 ∈ J
      · exact hJ u huJ
      · have hvJ : v.1 ∈ J := by
          rcases huv with huJimg | hvJimg
          · exact (huJ (rt.mem_imageInI.mp huJimg)).elim
          · exact rt.mem_imageInI.mp hvJimg
        exact hB u (rt.adj_endpoint_mem_Bset hadj.symm hvJ huJ)
    have hv_eq : f v = g v := by
      by_cases hvJ : v.1 ∈ J
      · exact hJ v hvJ
      · have huJ : u.1 ∈ J := by
          rcases huv with huJimg | hvJimg
          · exact rt.mem_imageInI.mp huJimg
          · exact (hvJ (rt.mem_imageInI.mp hvJimg)).elim
        exact hB v (rt.adj_endpoint_mem_Bset hadj huJ hvJ)
    exact ⟨hu_eq, hv_eq⟩
  have hadj : rt.innerAdjJ B J f ↔ rt.innerAdjJ B J g := by
    constructor
    · intro h u v huv hadjuv
      have hpoint' := hpoint huv hadjuv
      rw [← hpoint'.1, ← hpoint'.2]
      exact h u v huv hadjuv
    · intro h u v huv hadjuv
      have hpoint' := hpoint huv hadjuv
      rw [hpoint'.1, hpoint'.2]
      exact h u v huv hadjuv
  by_cases hc : rt.innerColorJ B J f ∧ rt.innerAdjJ B J f
  · have hc' : rt.innerColorJ B J g ∧ rt.innerAdjJ B J g := ⟨hcol.mp hc.1, hadj.mp hc.2⟩
    unfold innerMassJ
    rw [if_pos hc, if_pos hc']
    apply Finset.prod_congr rfl
    intro z hz
    have hfz : f z = g z := hJ z (rt.mem_imageInI.mp hz)
    simp [innerWeight, hfz]
  · have hc' : ¬(rt.innerColorJ B J g ∧ rt.innerAdjJ B J g) := by
      intro h
      exact hc ⟨hcol.mpr h.1, hadj.mpr h.2⟩
    unfold innerMassJ
    rw [if_neg hc, if_neg hc']

noncomputable def extendInner (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) : ↥rt.I → U := by
  classical
  let lD : ↥D → U := fun d => l (Sum.inl d)
  let v0 : V := Classical.choose (rt.component_nonempty J.2)
  let hv0 : v0 ∈ J.1 := Classical.choose_spec (rt.component_nonempty J.2)
  let zFamily : (J' : ↥(rt.components D)) → (↥J'.1 → U) :=
    fun J' => if h : J' = J then h.symm ▸ zJ else fun _ => zJ ⟨v0, hv0⟩
  exact (rt.innerFunEquiv (U := U) D hDI).symm (lD, zFamily)

lemma extendInner_apply_D (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) (d : ↥D) :
    rt.extendInner D hDI l J zJ ⟨d.1, hDI d.2⟩ = l (Sum.inl d) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  let lD : ↥D → U := fun d => l (Sum.inl d)
  have hfst : (e (rt.extendInner D hDI l J zJ)).1 = lD := by
    unfold extendInner
    rw [e.apply_symm_apply]
  have hd := congrFun hfst d
  rw [rt.innerFunEquiv_fst] at hd
  simpa [lD] using hd

lemma extendInner_apply_J (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) (z : ↥J.1) :
    rt.extendInner D hDI l J zJ ⟨z.1, rt.component_subset_I J.2 z.2⟩ = zJ z := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  have hsnd : (e (rt.extendInner D hDI l J zJ)).2 J = zJ := by
    unfold extendInner
    rw [e.apply_symm_apply]
    simp
  have hz := congrFun hsnd z
  rw [rt.innerFunEquiv_snd] at hz
  exact hz

lemma innerMassJ_extendInner_local (B : BipartiteHost U) {D : Finset V}
    {hDI : D ⊆ rt.I} {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    (J : ↥(rt.components D)) {x : ↥rt.I → U}
    (hx : x ∈ rt.innerFiber D hDI l) :
    rt.innerMassJ B J.1 x =
      rt.innerMassJ B J.1 (rt.extendInner D hDI l J
        ((rt.innerFunEquiv (U := U) D hDI x).2 J)) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  apply rt.innerMassJ_eq_of_eq_on B
  · intro z hz
    have hxJ : x ⟨z.1, rt.component_subset_I J.2 hz⟩ = (e x).2 J ⟨z.1, hz⟩ := by
      rw [rt.innerFunEquiv_snd]
    have hextJ : rt.extendInner D hDI l J ((e x).2 J)
        ⟨z.1, rt.component_subset_I J.2 hz⟩ = (e x).2 J ⟨z.1, hz⟩ :=
      rt.extendInner_apply_J D hDI l J ((e x).2 J) ⟨z.1, hz⟩
    rw [hxJ, hextJ]
  · intro z hzB
    have hzD : z.1 ∈ D := rt.component_Bset_subset_D J.2 hzB
    have hxD : x ⟨z.1, rt.Bset_subset_I J.1 hzB⟩ = l (Sum.inl ⟨z.1, hzD⟩) := by
      have hfst : (e x).1 = (fun d : ↥D => l (Sum.inl d)) :=
        (rt.mem_innerFiber_iff_fst D hDI l x).mp hx
      have hdd := congrFun hfst ⟨z.1, hzD⟩
      rw [rt.innerFunEquiv_fst] at hdd
      simpa using hdd
    have hextD : rt.extendInner D hDI l J ((e x).2 J)
        ⟨z.1, rt.Bset_subset_I J.1 hzB⟩ = l (Sum.inl ⟨z.1, hzD⟩) :=
      rt.extendInner_apply_D D hDI l J ((e x).2 J) ⟨z.1, hzD⟩
    rw [hxD, hextD]

lemma innerMassD_eq_of_eq_on_D (B : BipartiteHost U) {D : Finset V}
    {f g : ↥rt.I → U}
    (hD : ∀ z : ↥rt.I, z.1 ∈ D → f z = g z) :
    rt.innerMassD B D f = rt.innerMassD B D g := by
  classical
  have hcol : rt.innerColorD B D f ↔ rt.innerColorD B D g := by
    constructor
    · intro h z hz
      have hfz := hD z (rt.mem_imageInI.mp hz)
      rw [← hfz]
      exact h z hz
    · intro h z hz
      have hfz := hD z (rt.mem_imageInI.mp hz)
      rw [hfz]
      exact h z hz
  have hadj : rt.innerAdjD B D f ↔ rt.innerAdjD B D g := by
    constructor
    · intro h u v hu hv huv
      have hfu := hD u (rt.mem_imageInI.mp hu)
      have hfv := hD v (rt.mem_imageInI.mp hv)
      rw [← hfu, ← hfv]
      exact h u v hu hv huv
    · intro h u v hu hv huv
      have hfu := hD u (rt.mem_imageInI.mp hu)
      have hfv := hD v (rt.mem_imageInI.mp hv)
      rw [hfu, hfv]
      exact h u v hu hv huv
  by_cases hc : rt.innerColorD B D f ∧ rt.innerAdjD B D f
  · have hc' : rt.innerColorD B D g ∧ rt.innerAdjD B D g := ⟨hcol.mp hc.1, hadj.mp hc.2⟩
    unfold innerMassD
    rw [if_pos hc, if_pos hc']
    apply Finset.prod_congr rfl
    intro z hz
    have hfz := hD z (rt.mem_imageInI.mp hz)
    simp [innerWeight, hfz]
  · have hc' : ¬(rt.innerColorD B D g ∧ rt.innerAdjD B D g) := by
      intro h
      exact hc ⟨hcol.mpr h.1, hadj.mpr h.2⟩
    unfold innerMassD
    rw [if_neg hc, if_neg hc']

lemma blockDist_inl_lRootBlock_mass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {J : Finset V} (hJ : J ∈ rt.components D) (x : ↥rt.I → U) :
    (rt.blockDist B hpos D K x (Sum.inl ⟨J, hJ⟩)).mass
        (rt.lRootBlock D hDI l ⟨J, hJ⟩) =
      (K J (fun v : ↥J => x ⟨v.1, rt.component_subset_I hJ v.2⟩)).mass
        (rt.lRootJ D hDI l ⟨J, hJ⟩) := by
  classical
  change (rt.blockDist B hpos D K x (Sum.inl ⟨J, hJ⟩)).mass
      (rt.rootBlockFunEquiv (U := U) J (rt.lRootJ D hDI l ⟨J, hJ⟩)) =
    (K J (fun v : ↥J => x ⟨v.1, rt.component_subset_I hJ v.2⟩)).mass
      (rt.lRootJ D hDI l ⟨J, hJ⟩)
  exact rt.blockDist_inl_mass B hpos D K hJ x (rt.lRootJ D hDI l ⟨J, hJ⟩)

noncomputable def localPhaseWeight (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) : ℝ :=
  rt.innerMassJ B J.1 (rt.extendInner D hDI l J zJ) *
    (K J.1 zJ).mass (rt.lRootJ D hDI l J)

lemma phaseLocalJ_eq_localPhaseWeight (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (w : ↥rt.R → U)
    (hw : w ∈ rt.rootFiber D hDI l) (x : ↥rt.I → U)
    (hx : x ∈ rt.innerFiber D hDI l) :
    rt.phaseLocalJ B hpos D K J x w =
      rt.localPhaseWeight B hpos D hDI K l J
        ((rt.innerFunEquiv (U := U) D hDI x).2 J) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  let zJ : ↥J.1 → U := (e x).2 J
  have hphase := rt.phaseLocalJ_eq_of_mem_rootFiber B hpos D hDI K l w hw J x
  rw [hphase]
  have hinner := rt.innerMassJ_extendInner_local (B := B) (D := D) (hDI := hDI) (l := l) J hx
  have hblock := rt.blockDist_inl_lRootBlock_mass B hpos D hDI K l J.2 x
  rw [hblock, hinner]
  have hxJ : (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩) = zJ := by
    funext v
    change x ⟨v.1, rt.component_subset_I J.2 v.2⟩ = (e x).2 J v
    rw [rt.innerFunEquiv_snd]
  rw [hxJ]
  rfl

lemma sum_rootFiber_phaseMass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U) :
    (∑ w ∈ rt.rootFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass (x, w)) =
      (rt.innerMassD B D x / (ecard B.G : ℝ)) *
        ∏ J : ↥(rt.components D),
          (rt.innerMassJ B J.1 x *
            (rt.blockDist B hpos D K x (Sum.inl J)).mass
              (rt.lRootBlock D hDI l J)) := by
  let A : ℝ := rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun : (↥rt.R → U) → ℝ := fun w => ∏ r : ↥(rt.Rset D),
    (rt.blockDist B hpos D K x (Sum.inr r)).mass (rt.rootDBlocks D w r)
  let C : ℝ := ∏ J : ↥(rt.components D),
    (rt.innerMassJ B J.1 x *
      (rt.blockDist B hpos D K x (Sum.inl J)).mass (rt.lRootBlock D hDI l J))
  have hterm : ∀ w ∈ rt.rootFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass (x, w) = (A * Bfun w) * C := by
    intro w hw
    rw [rt.phaseMass_factor B hpos hE D K hDI x w]
    rw [rt.phaseFactorD_eq_rootDBlocks B hpos D K x w]
    have hprod : (∏ J : ↥(rt.components D), rt.phaseLocalJ B hpos D K J x w) =
        ∏ J : ↥(rt.components D),
          (rt.innerMassJ B J.1 x *
            (rt.blockDist B hpos D K x (Sum.inl J)).mass
              (rt.lRootBlock D hDI l J)) := by
      apply Finset.prod_congr rfl
      intro J _
      exact rt.phaseLocalJ_eq_of_mem_rootFiber B hpos D hDI K l w hw J x
    rw [hprod]
  have hsumB : (∑ w ∈ rt.rootFiber D hDI l, Bfun w) = 1 := by
    let g : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) → ℝ :=
      fun family => ∏ r : ↥(rt.Rset D),
        (rt.blockDist B hpos D K x (Sum.inr r)).mass (family (Sum.inr r))
    have hB : (∑ w ∈ rt.rootFiber D hDI l, Bfun w) =
        ∑ w ∈ rt.rootFiber D hDI l,
          g ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w) := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [Bfun, g, rootDBlocks]
    rw [hB, rt.sum_rootFiber_eq D hDI l g]
    simpa [g, rootBlockFamily] using rt.sum_rootD_product B hpos D K x
  calc
    (∑ w ∈ rt.rootFiber D hDI l, (rt.innerPhaseLaw B hpos hE D K).mass (x, w))
        = ∑ w ∈ rt.rootFiber D hDI l, (A * Bfun w) * C := by
            apply Finset.sum_congr rfl
            intro w hw
            exact hterm w hw
    _ = (A * C) * ∑ w ∈ rt.rootFiber D hDI l, Bfun w := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro w hw
            ring
    _ = (A * C) * 1 := by rw [hsumB]
    _ = A * C := by ring

lemma sum_rootFiber_phaseMass_fix (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    (r : ↥(rt.Rset D)) (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U) :
    (∑ w ∈ rt.rootFiber D hDI l,
      if rt.rootDBlocks D w r = g0 then
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0) =
      (rt.innerMassD B D x / (ecard B.G : ℝ)) *
        (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 *
        ∏ J : ↥(rt.components D),
          (rt.innerMassJ B J.1 x *
            (rt.blockDist B hpos D K x (Sum.inl J)).mass
              (rt.lRootBlock D hDI l J)) := by
  classical
  let A : ℝ := rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun : (↥rt.R → U) → ℝ := fun w => ∏ r' : ↥(rt.Rset D),
    (rt.blockDist B hpos D K x (Sum.inr r')).mass (rt.rootDBlocks D w r')
  let C : ℝ := ∏ J : ↥(rt.components D),
    (rt.innerMassJ B J.1 x *
      (rt.blockDist B hpos D K x (Sum.inl J)).mass (rt.lRootBlock D hDI l J))
  have hterm : ∀ w ∈ rt.rootFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass (x, w) = (A * Bfun w) * C := by
    intro w hw
    rw [rt.phaseMass_factor B hpos hE D K hDI x w]
    rw [rt.phaseFactorD_eq_rootDBlocks B hpos D K x w]
    have hprod : (∏ J : ↥(rt.components D), rt.phaseLocalJ B hpos D K J x w) =
        ∏ J : ↥(rt.components D),
          (rt.innerMassJ B J.1 x *
            (rt.blockDist B hpos D K x (Sum.inl J)).mass
              (rt.lRootBlock D hDI l J)) := by
      apply Finset.prod_congr rfl
      intro J _
      exact rt.phaseLocalJ_eq_of_mem_rootFiber B hpos D hDI K l w hw J x
    rw [hprod]
  have hsumB_fix : (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r = g0 then Bfun w else 0) =
      (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 := by
    let p : (r' : ↥(rt.Rset D)) →
        FinProb (↥(rt.rootBlockIndex D (Sum.inr r')) → U) :=
      fun r' => rt.blockDist B hpos D K x (Sum.inr r')
    let g : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) → ℝ :=
      fun family => if family (Sum.inr r) = g0 then
        ∏ r' : ↥(rt.Rset D), (p r').mass (family (Sum.inr r')) else 0
    have hrootD : ∀ (w : ↥rt.R → U) (r' : ↥(rt.Rset D)),
        rt.rootDBlocks D w r' =
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w (Sum.inr r') := fun w r' => rfl
    have hB : (∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r = g0 then Bfun w else 0) =
        ∑ w ∈ rt.rootFiber D hDI l,
          g ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w) := by
      apply Finset.sum_congr rfl
      intro w hw
      simp only [Bfun, g, p, hrootD]
    rw [hB, rt.sum_rootFiber_eq D hDI l g]
    have hfam : ∀ (z : (r' : ↥(rt.Rset D)) →
        (↥(rt.rootBlockIndex D (Sum.inr r')) → U))
        (r' : ↥(rt.Rset D)),
        rt.rootBlockFamily D hDI l z (Sum.inr r') = z r' := fun z r' => rfl
    have hpi : (∑ z : (r' : ↥(rt.Rset D)) →
        (↥(rt.rootBlockIndex D (Sum.inr r')) → U),
        g (rt.rootBlockFamily D hDI l z)) =
        (FinProb.pi p).prob (Finset.univ.filter (fun z => z r = g0)) := by
      rw [FinProb.prob, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z r = g0
      · simp only [g, p, hfam, hz, FinProb.pi_apply]
      · simp only [g, p, hfam, hz, FinProb.pi_apply]
    rw [hpi]
    have h := FinProb.pi_marginal p r g0
    convert h using 2
    · ext z
      simp
  calc
    (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r = g0 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0)
        = ∑ w ∈ rt.rootFiber D hDI l,
            if rt.rootDBlocks D w r = g0 then (A * Bfun w) * C else 0 := by
          apply Finset.sum_congr rfl
          intro w hw
          by_cases hz : rt.rootDBlocks D w r = g0
          · simp [hz, hterm w hw]
          · simp [hz]
    _ = (A * C) * ∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r = g0 then Bfun w else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          by_cases hz : rt.rootDBlocks D w r = g0
          · simp [hz]
            ring
          · simp [hz]
    _ = (A * C) * (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 := by
          rw [hsumB_fix]
    _ = (rt.innerMassD B D x / (ecard B.G : ℝ)) *
          (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 *
          ∏ J : ↥(rt.components D),
            (rt.innerMassJ B J.1 x *
              (rt.blockDist B hpos D K x (Sum.inl J)).mass
                (rt.lRootBlock D hDI l J)) := by
          simp [A, C]
          ring

lemma sum_rootFiber_phaseMass_fix₂ (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (x : ↥rt.I → U)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (g1 : ↥(rt.rootBlockIndex D (Sum.inr r1)) → U)
    (g2 : ↥(rt.rootBlockIndex D (Sum.inr r2)) → U) :
    (∑ w ∈ rt.rootFiber D hDI l,
      if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0) =
      (rt.innerMassD B D x / (ecard B.G : ℝ)) *
        (rt.blockDist B hpos D K x (Sum.inr r1)).mass g1 *
        (rt.blockDist B hpos D K x (Sum.inr r2)).mass g2 *
        ∏ J : ↥(rt.components D),
          (rt.innerMassJ B J.1 x *
            (rt.blockDist B hpos D K x (Sum.inl J)).mass
              (rt.lRootBlock D hDI l J)) := by
  classical
  let A : ℝ := rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun : (↥rt.R → U) → ℝ := fun w => ∏ r' : ↥(rt.Rset D),
    (rt.blockDist B hpos D K x (Sum.inr r')).mass (rt.rootDBlocks D w r')
  let C : ℝ := ∏ J : ↥(rt.components D),
    (rt.innerMassJ B J.1 x *
      (rt.blockDist B hpos D K x (Sum.inl J)).mass (rt.lRootBlock D hDI l J))
  have hterm : ∀ w ∈ rt.rootFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass (x, w) = (A * Bfun w) * C := by
    intro w hw
    rw [rt.phaseMass_factor B hpos hE D K hDI x w]
    rw [rt.phaseFactorD_eq_rootDBlocks B hpos D K x w]
    have hprod : (∏ J : ↥(rt.components D), rt.phaseLocalJ B hpos D K J x w) =
        ∏ J : ↥(rt.components D),
          (rt.innerMassJ B J.1 x *
            (rt.blockDist B hpos D K x (Sum.inl J)).mass
              (rt.lRootBlock D hDI l J)) := by
      apply Finset.prod_congr rfl
      intro J _
      exact rt.phaseLocalJ_eq_of_mem_rootFiber B hpos D hDI K l w hw J x
    rw [hprod]
  have hsumB_fix : (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
          Bfun w else 0) =
      (rt.blockDist B hpos D K x (Sum.inr r1)).mass g1 *
        (rt.blockDist B hpos D K x (Sum.inr r2)).mass g2 := by
    let p : (r' : ↥(rt.Rset D)) →
        FinProb (↥(rt.rootBlockIndex D (Sum.inr r')) → U) :=
      fun r' => rt.blockDist B hpos D K x (Sum.inr r')
    let g : (∀ b : rt.BlockIndex D, ↥(rt.rootBlockIndex D b) → U) → ℝ :=
      fun family => if family (Sum.inr r1) = g1 ∧ family (Sum.inr r2) = g2 then
        ∏ r' : ↥(rt.Rset D), (p r').mass (family (Sum.inr r')) else 0
    have hrootD : ∀ (w : ↥rt.R → U) (r' : ↥(rt.Rset D)),
        rt.rootDBlocks D w r' =
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w (Sum.inr r') := fun w r' => rfl
    have hB : (∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
            Bfun w else 0) =
        ∑ w ∈ rt.rootFiber D hDI l,
          g ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w) := by
      apply Finset.sum_congr rfl
      intro w hw
      simp only [Bfun, g, p, hrootD]
    rw [hB, rt.sum_rootFiber_eq D hDI l g]
    have hfam : ∀ (z : (r' : ↥(rt.Rset D)) →
        (↥(rt.rootBlockIndex D (Sum.inr r')) → U))
        (r' : ↥(rt.Rset D)),
        rt.rootBlockFamily D hDI l z (Sum.inr r') = z r' := fun z r' => rfl
    have hpi : (∑ z : (r' : ↥(rt.Rset D)) →
        (↥(rt.rootBlockIndex D (Sum.inr r')) → U),
        g (rt.rootBlockFamily D hDI l z)) =
        (FinProb.pi p).prob (Finset.univ.filter (fun z =>
          z r1 = g1 ∧ z r2 = g2)) := by
      rw [FinProb.prob, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z r1 = g1 ∧ z r2 = g2
      · simp only [g, p, hfam, hz, FinProb.pi_apply]
      · simp only [g, p, hfam, hz, FinProb.pi_apply]
    rw [hpi]
    exact FinProb.pi_prob_two p h12 g1 g2
  calc
    (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0)
        = ∑ w ∈ rt.rootFiber D hDI l,
            if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
              (A * Bfun w) * C else 0 := by
          apply Finset.sum_congr rfl
          intro w hw
          by_cases hz : rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
          · simp [hz, hterm w hw]
          · simp [hz]
    _ = (A * C) * ∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
            Bfun w else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          by_cases hz : rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
          · simp [hz]
            ring
          · simp [hz]
    _ = (A * C) * ((rt.blockDist B hpos D K x (Sum.inr r1)).mass g1 *
          (rt.blockDist B hpos D K x (Sum.inr r2)).mass g2) := by
          rw [hsumB_fix]
    _ = (rt.innerMassD B D x / (ecard B.G : ℝ)) *
          (rt.blockDist B hpos D K x (Sum.inr r1)).mass g1 *
          (rt.blockDist B hpos D K x (Sum.inr r2)).mass g2 *
          ∏ J : ↥(rt.components D),
            (rt.innerMassJ B J.1 x *
              (rt.blockDist B hpos D K x (Sum.inl J)).mass
                (rt.lRootBlock D hDI l J)) := by
          simp [A, C]
          ring

lemma innerFiber_apply_D {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {x : ↥rt.I → U}
    (hx : x ∈ rt.innerFiber D hDI l) {z : ↥rt.I} (hzD : z.1 ∈ D) :
    x z = l (Sum.inl ⟨z.1, hzD⟩) := by
  classical
  have hfst := (rt.mem_innerFiber_iff_fst D hDI l x).mp hx
  have h := congrFun hfst ⟨z.1, hzD⟩
  rw [rt.innerFunEquiv_fst] at h
  simpa using h

lemma innerMassD_eq_on_innerFiber (B : BipartiteHost U) {D : Finset V}
    {hDI : D ⊆ rt.I} {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {x x' : ↥rt.I → U}
    (hx : x ∈ rt.innerFiber D hDI l) (hx' : x' ∈ rt.innerFiber D hDI l) :
    rt.innerMassD B D x = rt.innerMassD B D x' := by
  classical
  apply rt.innerMassD_eq_of_eq_on_D B
  intro z hzD
  rw [rt.innerFiber_apply_D hx hzD, rt.innerFiber_apply_D hx' hzD]

lemma blockDist_inr_eq_on_innerFiber (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {x x' : ↥rt.I → U}
    (hx : x ∈ rt.innerFiber D hDI l) (hx' : x' ∈ rt.innerFiber D hDI l)
    (r : ↥(rt.Rset D)) (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U) :
    (rt.blockDist B hpos D K x (Sum.inr r)).mass g0 =
      (rt.blockDist B hpos D K x' (Sum.inr r)).mass g0 := by
  rw [rt.blockDist_inr_mass_eq B hpos D K x r g0,
    rt.blockDist_inr_mass_eq B hpos D K x' r g0]
  have hD : (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩).1 ∈ D :=
    rt.rootParent_mem_of_mem_Rset (D := D) r.2
  have hx_parent : x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩) =
      x' (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩) := by
    rw [rt.innerFiber_apply_D hx hD, rt.innerFiber_apply_D hx' hD]
  rw [hx_parent]

lemma localBlockMass_eq_localPhaseWeight (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (x : ↥rt.I → U)
    (hx : x ∈ rt.innerFiber D hDI l) :
    rt.innerMassJ B J.1 x *
        (rt.blockDist B hpos D K x (Sum.inl J)).mass (rt.lRootBlock D hDI l J) =
      rt.localPhaseWeight B hpos D hDI K l J
        ((rt.innerFunEquiv (U := U) D hDI x).2 J) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  let zJ : ↥J.1 → U := (e x).2 J
  have hinner := rt.innerMassJ_extendInner_local (B := B) (D := D) (hDI := hDI) (l := l) J hx
  have hblock := rt.blockDist_inl_lRootBlock_mass B hpos D hDI K l J.2 x
  rw [hinner, hblock]
  have hxJ : (fun v : ↥J.1 => x ⟨v.1, rt.component_subset_I J.2 v.2⟩) = zJ := by
    funext v
    change x ⟨v.1, rt.component_subset_I J.2 v.2⟩ = (e x).2 J v
    rw [rt.innerFunEquiv_snd]
  rw [hxJ]
  rfl

lemma phaseFiber_mass_factor (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω) =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) := by
  classical
  calc
    (∑ ω ∈ rt.phaseFiber D hDI l, (rt.innerPhaseLaw B hpos hE D K).mass ω)
        = ∑ x ∈ rt.innerFiber D hDI l,
            ∑ w ∈ rt.rootFiber D hDI l,
              (rt.innerPhaseLaw B hpos hE D K).mass (x, w) := by
          rw [rt.sum_phaseFiber]
    _ = ∑ x ∈ rt.innerFiber D hDI l,
          (rt.innerMassD B D x / (ecard B.G : ℝ)) *
            ∏ J : ↥(rt.components D),
              (rt.innerMassJ B J.1 x *
                (rt.blockDist B hpos D K x (Sum.inl J)).mass
                  (rt.lRootBlock D hDI l J)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact rt.sum_rootFiber_phaseMass B hpos hE D hDI K l x
    _ = ∑ x ∈ rt.innerFiber D hDI l,
          (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
            ∏ J : ↥(rt.components D),
              (rt.innerMassJ B J.1 x *
                (rt.blockDist B hpos D K x (Sum.inl J)).mass
                  (rt.lRootBlock D hDI l J)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [rt.innerMassD_eq_on_innerFiber B hx hx0]
    _ = (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          ∑ x ∈ rt.innerFiber D hDI l,
            ∏ J : ↥(rt.components D),
              (rt.innerMassJ B J.1 x *
                (rt.blockDist B hpos D K x (Sum.inl J)).mass
                  (rt.lRootBlock D hDI l J)) := by
          rw [Finset.mul_sum]
    _ = (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          ∑ x ∈ rt.innerFiber D hDI l,
            ∏ J : ↥(rt.components D),
              rt.localPhaseWeight B hpos D hDI K l J
                ((rt.innerFunEquiv (U := U) D hDI x).2 J) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.prod_congr rfl
          intro J _
          exact rt.localBlockMass_eq_localPhaseWeight B hpos D hDI K l J x hx
    _ = (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          ∏ J : ↥(rt.components D),
            (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) := by
          rw [rt.sum_innerFiber_prod D hDI l
            (fun J zJ => rt.localPhaseWeight B hpos D hDI K l J zJ)]

noncomputable def lLocalB (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (J : ↥(rt.components D)) :
    ↥(rt.Bset J.1) → U :=
  fun b => l (Sum.inl ⟨b.1, rt.component_Bset_subset_D J.2 b.2⟩)

lemma localW_of_phaseFiber {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l) (J : ↥(rt.components D)) :
    rt.localW J.1 ω = rt.lRootJ D hDI l J := by
  classical
  have hroot : ω.2 ∈ rt.rootFiber D hDI l := by
    rw [rt.phaseFiber_eq_product] at hω
    exact (Finset.mem_product.mp hω).2
  exact rt.localW_eq_lRootJ_of_mem_rootFiber hroot J

lemma localB_of_phaseFiber {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l) (J : ↥(rt.components D)) :
    rt.localB J.1 ω = rt.lLocalB D hDI l J := by
  classical
  have hinner : ω.1 ∈ rt.innerFiber D hDI l := by
    rw [rt.phaseFiber_eq_product] at hω
    exact (Finset.mem_product.mp hω).1
  funext b
  have hbD : b.1 ∈ D := rt.component_Bset_subset_D J.2 b.2
  have h := rt.innerFiber_apply_D (z := ⟨b.1, rt.Bset_subset_I J.1 b.2⟩) hinner hbD
  simpa [localB, restrictB, lLocalB] using h

lemma phaseEvent_of_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (τ : ℝ) {ω ω' : rt.Sample U}
    (hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI ω')
    (hω : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ) :
    ω' ∈ rt.phaseEvent B hpos hE D hDI K h τ := by
  classical
  have hpred := (Finset.mem_filter.mp hω).2
  have hωF : ω ∈ rt.phaseFiber D hDI (rt.phaseCoords D hDI ω) :=
    (rt.mem_phaseFiber).mpr rfl
  have hω'F : ω' ∈ rt.phaseFiber D hDI (rt.phaseCoords D hDI ω) :=
    (rt.mem_phaseFiber).mpr hcoords.symm
  simp only [phaseEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rw [← hcoords]
    exact hpred.1
  · intro J hJ
    have hW : rt.localW J ω' = rt.localW J ω := by
      rw [rt.localW_of_phaseFiber hω'F ⟨J, hJ⟩,
        rt.localW_of_phaseFiber hωF ⟨J, hJ⟩]
    have hB : rt.localB J ω' = rt.localB J ω := by
      rw [rt.localB_of_phaseFiber hω'F ⟨J, hJ⟩,
        rt.localB_of_phaseFiber hωF ⟨J, hJ⟩]
    rw [hW, hB]
    exact hpred.2 J hJ

lemma phaseFiber_mass_factor_prod (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (F : (J : ↥(rt.components D)) → (↥J.1 → U) → ℝ)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω *
          ∏ J : ↥(rt.components D),
            F J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U,
            rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  let A : ℝ := rt.innerMassD B D x0 / (ecard B.G : ℝ)
  change (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        ∏ J : ↥(rt.components D), F J ((e ω.1).2 J)) =
    A * ∏ J : ↥(rt.components D),
      (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ)
  have hstep1 : (∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω *
          ∏ J : ↥(rt.components D), F J ((e ω.1).2 J)) =
      ∑ x ∈ rt.innerFiber D hDI l,
        ∑ w ∈ rt.rootFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
            ∏ J : ↥(rt.components D), F J ((e x).2 J) := by
    rw [rt.sum_phaseFiber D hDI l (fun ω =>
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        ∏ J : ↥(rt.components D), F J ((e ω.1).2 J))]
  calc
    (∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω *
          ∏ J : ↥(rt.components D), F J ((e ω.1).2 J))
        = ∑ x ∈ rt.innerFiber D hDI l,
            ∑ w ∈ rt.rootFiber D hDI l,
              (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
                ∏ J : ↥(rt.components D), F J ((e x).2 J) := hstep1
    _ = ∑ x ∈ rt.innerFiber D hDI l,
          (∑ w ∈ rt.rootFiber D hDI l,
            (rt.innerPhaseLaw B hpos hE D K).mass (x, w)) *
            ∏ J : ↥(rt.components D), F J ((e x).2 J) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.sum_mul]
    _ = ∑ x ∈ rt.innerFiber D hDI l,
          ((rt.innerMassD B D x / (ecard B.G : ℝ)) *
            ∏ J : ↥(rt.components D),
              (rt.innerMassJ B J.1 x *
                (rt.blockDist B hpos D K x (Sum.inl J)).mass
                  (rt.lRootBlock D hDI l J))) *
            ∏ J : ↥(rt.components D), F J ((e x).2 J) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [rt.sum_rootFiber_phaseMass B hpos hE D hDI K l x]
    _ = ∑ x ∈ rt.innerFiber D hDI l,
          A *
            ((∏ J : ↥(rt.components D),
              (rt.innerMassJ B J.1 x *
                (rt.blockDist B hpos D K x (Sum.inl J)).mass
                  (rt.lRootBlock D hDI l J))) *
              ∏ J : ↥(rt.components D), F J ((e x).2 J)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [rt.innerMassD_eq_on_innerFiber B hx hx0]
          ring
    _ = A * ∑ x ∈ rt.innerFiber D hDI l,
          ((∏ J : ↥(rt.components D),
            (rt.innerMassJ B J.1 x *
              (rt.blockDist B hpos D K x (Sum.inl J)).mass
                (rt.lRootBlock D hDI l J))) *
            ∏ J : ↥(rt.components D), F J ((e x).2 J)) := by
          rw [← Finset.mul_sum]
    _ = A * ∑ x ∈ rt.innerFiber D hDI l,
          ∏ J : ↥(rt.components D),
            ((rt.innerMassJ B J.1 x *
              (rt.blockDist B hpos D K x (Sum.inl J)).mass
                (rt.lRootBlock D hDI l J)) * F J ((e x).2 J)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.prod_mul_distrib]
    _ = A * ∑ x ∈ rt.innerFiber D hDI l,
          ∏ J : ↥(rt.components D),
            (rt.localPhaseWeight B hpos D hDI K l J ((e x).2 J) *
              F J ((e x).2 J)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.prod_congr rfl
          intro J _
          rw [rt.localBlockMass_eq_localPhaseWeight B hpos D hDI K l J x hx]
    _ = A * ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U,
            rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ) := by
          congr 1
          rw [rt.sum_innerFiber_prod D hDI l
            (fun J zJ => rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ)]

noncomputable def localTest
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (J : ↥(rt.components D))
    (zJ : ↥J.1 → U) : ℝ :=
  h J.1 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)

lemma localObservable_eq_localTest
    {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} {ω : rt.Sample U}
    (hω : ω ∈ rt.phaseFiber D hDI l)
    (J : ↥(rt.components D))
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ) :
    h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω) =
      rt.localTest h D hDI l J
        ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  have hx : rt.localX J.2 ω = (e ω.1).2 J := by
    funext z
    rw [rt.innerFunEquiv_snd]
    rfl
  rw [hx, rt.localW_of_phaseFiber hω J, rt.localB_of_phaseFiber hω J]
  rfl

noncomputable def acceptanceProduct (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (ω : rt.Sample U) : ℝ :=
  ∏ J : ↥(rt.components D),
    rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)

lemma acceptanceProduct_nonneg (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (ω : rt.Sample U) :
    0 ≤ rt.acceptanceProduct B hpos D hDI K h l ω := by
  classical
  unfold acceptanceProduct
  apply Finset.prod_nonneg
  intro J _
  exact (hsupp J.1 J.2 ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)
    (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).1

noncomputable def acceptanceProductOfInner (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x : ↥rt.I → U) : ℝ :=
  ∏ J : ↥(rt.components D),
    rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI x).2 J)

lemma acceptanceProduct_eq_ofInner (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    rt.acceptanceProduct B hpos D hDI K h l (x, w) =
      rt.acceptanceProductOfInner B hpos D hDI K h l x := by
  rfl

noncomputable def pairEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J J' : ↥(rt.components D)) (v : ↥J.1) (v' : ↥J'.1) :
    Finset (rt.Sample U) :=
  (rt.phaseFiber D hDI l).filter (fun ω =>
    rt.localX J.2 ω v = rt.localX J'.2 ω v')

noncomputable def pairAtomEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J J' : ↥(rt.components D)) (v : ↥J.1) (v' : ↥J'.1) (a : U) :
    Finset (rt.Sample U) :=
  (rt.phaseFiber D hDI l).filter (fun ω =>
    rt.localX J.2 ω v = a ∧ rt.localX J'.2 ω v' = a)

lemma pairAtomEvent_disjoint {D : Finset V} {hDI : D ⊆ rt.I}
    {l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U}
    {J J' : ↥(rt.components D)} {v : ↥J.1} {v' : ↥J'.1} {a b : U}
    (hab : a ≠ b) :
    Disjoint (rt.pairAtomEvent D hDI l J J' v v' a)
      (rt.pairAtomEvent D hDI l J J' v v' b) := by
  classical
  rw [Finset.disjoint_left]
  intro ω hωa hωb
  have ha := (Finset.mem_filter.mp hωa).2.1
  have hb := (Finset.mem_filter.mp hωb).2.1
  exact hab (ha.symm.trans hb)

lemma pairEvent_eq_biUnion (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J J' : ↥(rt.components D)) (v : ↥J.1) (v' : ↥J'.1) :
    rt.pairEvent D hDI l J J' v v' =
      (Finset.univ : Finset U).biUnion
        (fun a => rt.pairAtomEvent D hDI l J J' v v' a) := by
  classical
  ext ω
  constructor
  · intro hω
    have hωF : ω ∈ rt.phaseFiber D hDI l := (Finset.mem_filter.mp hω).1
    have hEq : rt.localX J.2 ω v = rt.localX J'.2 ω v' :=
      (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨rt.localX J.2 ω v, Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨hωF, ?_⟩
    exact ⟨rfl, hEq.symm⟩
  · intro hω
    rcases Finset.mem_biUnion.mp hω with ⟨a, _, hωa⟩
    have hωF := (Finset.mem_filter.mp hωa).1
    have hval := (Finset.mem_filter.mp hωa).2
    exact Finset.mem_filter.mpr ⟨hωF, by rw [hval.1, hval.2]⟩

noncomputable def oneAtomEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U) :
    Finset (rt.Sample U) :=
  (rt.phaseFiber D hDI l).filter (fun ω => rt.localX J.2 ω v = a)

noncomputable def acceptedMass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (S : Finset (rt.Sample U)) : ℝ :=
  ∑ ω ∈ S, (rt.innerPhaseLaw B hpos hE D K).mass ω *
    rt.acceptanceProduct B hpos D hDI K h l ω

lemma acceptedMass_phaseFiber_factor (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U,
            rt.localPhaseWeight B hpos D hDI K l J zJ *
              rt.localTest h D hDI l J zJ) := by
  classical
  unfold acceptedMass
  have hterm : ∀ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω =
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        ∏ J : ↥(rt.components D),
          rt.localTest h D hDI l J
            ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) := by
    rintro ⟨x, w⟩ hω
    rw [rt.acceptanceProduct_eq_ofInner B hpos D hDI K h l x w]
    unfold acceptanceProductOfInner
    rfl
  rw [Finset.sum_congr rfl hterm]
  exact rt.phaseFiber_mass_factor_prod B hpos hE D hDI K l
    (fun J zJ => rt.localTest h D hDI l J zJ) x0 hx0

lemma phaseFiber_prob_factor (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l) :
    (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) =
      (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) := by
  rw [FinProb.prob]
  exact rt.phaseFiber_mass_factor B hpos hE D hDI K l x0 hx0

lemma acceptedMass_newRootBlock_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r : ↥(rt.Rset D)) (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U) :
    rt.acceptedMass B hpos hE D hDI K h l
        ((rt.phaseFiber D hDI l).filter (fun ω => rt.rootDBlocks D ω.2 r = g0))
      = (rt.blockDist B hpos D K x0 (Sum.inr r)).mass g0 *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let Acc : (↥rt.I → U) → ℝ := fun x =>
    ∏ J : ↥(rt.components D),
      rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI x).2 J)
  let Afun : (↥rt.I → U) → ℝ := fun x =>
    rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun : (↥rt.I → U) → ℝ := fun x =>
    (rt.blockDist B hpos D K x (Sum.inr r)).mass g0
  let Cfun : (↥rt.I → U) → ℝ := fun x =>
    ∏ J : ↥(rt.components D),
      (rt.innerMassJ B J.1 x *
        (rt.blockDist B hpos D K x (Sum.inl J)).mass
          (rt.lRootBlock D hDI l J))
  have hAcc : ∀ (x : ↥rt.I → U) (w : ↥rt.R → U),
      rt.acceptanceProduct B hpos D hDI K h l (x, w) = Acc x := by
    intro x w
    rfl
  unfold acceptedMass
  rw [Finset.sum_filter]
  rw [rt.sum_phaseFiber D hDI l (fun ω =>
    if rt.rootDBlocks D ω.2 r = g0 then
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω
    else 0)]
  conv_rhs =>
    rw [rt.sum_phaseFiber D hDI l (fun ω =>
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω)]
  simp only [hAcc]
  have hLHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r = g0 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x else 0)
      = Acc x * (Afun x * Bfun x * Cfun x) := by
    intro x _
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r = g0 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x else 0)
        = Acc x * (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r = g0 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0) from ?_]
    · rw [rt.sum_rootFiber_phaseMass_fix B hpos hE D hDI K l x r g0]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hz : rt.rootDBlocks D w r = g0
      · simp [hz]
        ring
      · simp [hz]
  have hRHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x)
      = Acc x * (Afun x * Cfun x) := by
    intro x _
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x)
        = Acc x * (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w)) from ?_]
    · rw [rt.sum_rootFiber_phaseMass B hpos hE D hDI K l x]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
  have hLHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r = g0 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x else 0)
      = ∑ x ∈ rt.innerFiber D hDI l, Acc x * (Afun x * Bfun x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hLHS_inner x hx
  have hRHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x)
      = ∑ x ∈ rt.innerFiber D hDI l, Acc x * (Afun x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hRHS_inner x hx
  rw [hLHS_outer]
  conv_rhs => rw [hRHS_outer]
  have hA : ∀ x ∈ rt.innerFiber D hDI l, Afun x = Afun x0 := by
    intro x hx
    simp only [Afun]
    rw [rt.innerMassD_eq_on_innerFiber B hx hx0]
  have hB : ∀ x ∈ rt.innerFiber D hDI l, Bfun x = Bfun x0 := by
    intro x hx
    simp only [Bfun]
    rw [rt.blockDist_inr_eq_on_innerFiber B hpos D hDI K l hx hx0 r g0]
  calc
    (∑ x ∈ rt.innerFiber D hDI l, Acc x * (Afun x * Bfun x * Cfun x))
        = ∑ x ∈ rt.innerFiber D hDI l,
            Acc x * (Afun x0 * Bfun x0 * Cfun x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx, hB x hx]
    _ = Afun x0 * Bfun x0 *
          (∑ x ∈ rt.innerFiber D hDI l, Acc x * Cfun x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun x0 * (Afun x0 *
          (∑ x ∈ rt.innerFiber D hDI l, Acc x * Cfun x)) := by
          ring
    _ = Bfun x0 * (∑ x ∈ rt.innerFiber D hDI l,
          Acc x * (Afun x0 * Cfun x)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun x0 * (∑ x ∈ rt.innerFiber D hDI l,
          Acc x * (Afun x * Cfun x)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx]

lemma acceptedMass_newRootPair_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (g1 : ↥(rt.rootBlockIndex D (Sum.inr r1)) → U)
    (g2 : ↥(rt.rootBlockIndex D (Sum.inr r2)) → U) :
    rt.acceptedMass B hpos hE D hDI K h l
        ((rt.phaseFiber D hDI l).filter (fun ω =>
          rt.rootDBlocks D ω.2 r1 = g1 ∧ rt.rootDBlocks D ω.2 r2 = g2))
      = (rt.blockDist B hpos D K x0 (Sum.inr r1)).mass g1 *
          (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass g2 *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let Acc : (↥rt.I → U) → ℝ := fun x =>
    ∏ J : ↥(rt.components D),
      rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI x).2 J)
  let Afun : (↥rt.I → U) → ℝ := fun x =>
    rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun1 : (↥rt.I → U) → ℝ := fun x =>
    (rt.blockDist B hpos D K x (Sum.inr r1)).mass g1
  let Bfun2 : (↥rt.I → U) → ℝ := fun x =>
    (rt.blockDist B hpos D K x (Sum.inr r2)).mass g2
  let Cfun : (↥rt.I → U) → ℝ := fun x =>
    ∏ J : ↥(rt.components D),
      (rt.innerMassJ B J.1 x *
        (rt.blockDist B hpos D K x (Sum.inl J)).mass
          (rt.lRootBlock D hDI l J))
  have hAcc : ∀ (x : ↥rt.I → U) (w : ↥rt.R → U),
      rt.acceptanceProduct B hpos D hDI K h l (x, w) = Acc x := by
    intro x w
    rfl
  unfold acceptedMass
  rw [Finset.sum_filter]
  rw [rt.sum_phaseFiber D hDI l (fun ω =>
    if rt.rootDBlocks D ω.2 r1 = g1 ∧ rt.rootDBlocks D ω.2 r2 = g2 then
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω
    else 0)]
  conv_rhs =>
    rw [rt.sum_phaseFiber D hDI l (fun ω =>
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        rt.acceptanceProduct B hpos D hDI K h l ω)]
  simp only [hAcc]
  have hLHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x else 0)
      = Acc x * (Afun x * Bfun1 x * Bfun2 x * Cfun x) := by
    intro x _
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x else 0)
        = Acc x * (∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
            (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0) from ?_]
    · rw [rt.sum_rootFiber_phaseMass_fix₂ B hpos hE D hDI K l x
        r1 r2 h12 g1 g2]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hz : rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
      · simp [hz]
        ring
      · simp [hz]
  have hRHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x)
      = Acc x * (Afun x * Cfun x) := by
    intro x _
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x)
        = Acc x * (∑ w ∈ rt.rootFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w)) from ?_]
    · rw [rt.sum_rootFiber_phaseMass B hpos hE D hDI K l x]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
  have hLHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x else 0)
      = ∑ x ∈ rt.innerFiber D hDI l,
          Acc x * (Afun x * Bfun1 x * Bfun2 x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hLHS_inner x hx
  have hRHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * Acc x)
      = ∑ x ∈ rt.innerFiber D hDI l, Acc x * (Afun x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hRHS_inner x hx
  rw [hLHS_outer]
  conv_rhs => rw [hRHS_outer]
  have hA : ∀ x ∈ rt.innerFiber D hDI l, Afun x = Afun x0 := by
    intro x hx
    simp only [Afun]
    rw [rt.innerMassD_eq_on_innerFiber B hx hx0]
  have hB1 : ∀ x ∈ rt.innerFiber D hDI l, Bfun1 x = Bfun1 x0 := by
    intro x hx
    simp only [Bfun1]
    rw [rt.blockDist_inr_eq_on_innerFiber B hpos D hDI K l hx hx0 r1 g1]
  have hB2 : ∀ x ∈ rt.innerFiber D hDI l, Bfun2 x = Bfun2 x0 := by
    intro x hx
    simp only [Bfun2]
    rw [rt.blockDist_inr_eq_on_innerFiber B hpos D hDI K l hx hx0 r2 g2]
  calc
    (∑ x ∈ rt.innerFiber D hDI l,
        Acc x * (Afun x * Bfun1 x * Bfun2 x * Cfun x))
        = ∑ x ∈ rt.innerFiber D hDI l,
            Acc x * (Afun x0 * Bfun1 x0 * Bfun2 x0 * Cfun x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx, hB1 x hx, hB2 x hx]
    _ = Afun x0 * Bfun1 x0 * Bfun2 x0 *
          (∑ x ∈ rt.innerFiber D hDI l, Acc x * Cfun x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun1 x0 * Bfun2 x0 * (Afun x0 *
          (∑ x ∈ rt.innerFiber D hDI l, Acc x * Cfun x)) := by
          ring
    _ = Bfun1 x0 * Bfun2 x0 * (∑ x ∈ rt.innerFiber D hDI l,
          Acc x * (Afun x0 * Cfun x)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun1 x0 * Bfun2 x0 * (∑ x ∈ rt.innerFiber D hDI l,
          Acc x * (Afun x * Cfun x)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx]

noncomputable def newRootPairCollisionEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (r1 r2 : ↥(rt.Rset D)) : Finset (rt.Sample U) :=
  (Finset.univ : Finset U).biUnion
    (fun a => (rt.phaseFiber D hDI l).filter (fun ω =>
      rt.rootDBlocks D ω.2 r1 = rt.constBlock D r1 a ∧
      rt.rootDBlocks D ω.2 r2 = rt.constBlock D r2 a))

lemma newRootPairCollision_acceptMass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootPairCollisionEvent D hDI l r1 r2) ≤
      (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let A : ℝ := rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  let E : U → Finset (rt.Sample U) := fun a =>
    (rt.phaseFiber D hDI l).filter (fun ω =>
      rt.rootDBlocks D ω.2 r1 = rt.constBlock D r1 a ∧
      rt.rootDBlocks D ω.2 r2 = rt.constBlock D r2 a)
  have hstep : rt.acceptedMass B hpos hE D hDI K h l
      (rt.newRootPairCollisionEvent D hDI l r1 r2) ≤
      ∑ a : U, rt.acceptedMass B hpos hE D hDI K h l (E a) := by
    have hLHS : rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootPairCollisionEvent D hDI l r1 r2) =
        ∑ x ∈ rt.newRootPairCollisionEvent D hDI l r1 r2, w x := rfl
    rw [hLHS]
    have hunion := weighted_biUnion_le w hw (Finset.univ : Finset U) E
    calc
      ∑ x ∈ rt.newRootPairCollisionEvent D hDI l r1 r2, w x
          ≤ ∑ a : U, ∑ x ∈ E a, w x := hunion
      _ = ∑ a : U, rt.acceptedMass B hpos hE D hDI K h l (E a) := by
            apply Finset.sum_congr rfl
            intro a _
            rfl
  have hterm : ∀ a : U,
      rt.acceptedMass B hpos hE D hDI K h l (E a) =
        (rt.blockDist B hpos D K x0 (Sum.inr r1)).mass (rt.constBlock D r1 a) *
          (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass (rt.constBlock D r2 a) * A := by
    intro a
    rw [rt.acceptedMass_newRootPair_eq B hpos hE D hDI K h l x0 hx0 r1 r2 h12
      (rt.constBlock D r1 a) (rt.constBlock D r2 a)]
  have hnonnegA : 0 ≤ A := by
    simp only [A]
    unfold acceptedMass
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hbound : (∑ a : U, rt.acceptedMass B hpos hE D hDI K h l (E a)) ≤
      (κ / B.avgDegree) * A := by
    simp_rw [hterm]
    have hterm_le : ∀ a : U,
        (rt.blockDist B hpos D K x0 (Sum.inr r1)).mass (rt.constBlock D r1 a) *
          (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass (rt.constBlock D r2 a) * A ≤
        (κ / B.avgDegree) *
          (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass (rt.constBlock D r2 a) * A := by
      intro a
      have h1 := rt.blockDist_inr_mass_le B hpos D K x0 r1 hNr hn
        (rt.constBlock D r1 a)
      have h2 : 0 ≤ (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass
          (rt.constBlock D r2 a) :=
        FinProb.mass_nonneg (rt.blockDist B hpos D K x0 (Sum.inr r2))
          (rt.constBlock D r2 a)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 h2) hnonnegA
    calc
      (∑ a : U,
          (rt.blockDist B hpos D K x0 (Sum.inr r1)).mass (rt.constBlock D r1 a) *
            (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass (rt.constBlock D r2 a) * A)
          ≤ ∑ a : U, (κ / B.avgDegree) *
              (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass (rt.constBlock D r2 a) * A :=
            Finset.sum_le_sum (fun a _ => hterm_le a)
      _ = (κ / B.avgDegree) * A *
            (∑ a : U, (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass
              (rt.constBlock D r2 a)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
      _ = (κ / B.avgDegree) * A := by
            rw [rt.sum_blockDist_const B hpos D K x0 r2]
            ring
  exact le_trans hstep (by simpa [A] using hbound)

abbrev NewRootPairIndex (D : Finset V) : Type _ :=
  Σ r1 : ↥(rt.Rset D), ↥(rt.Rset D)

noncomputable def newRootNewRootCollisionEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.NewRootPairIndex D)).biUnion
    (fun p => if p.1 = p.2 then ∅ else rt.newRootPairCollisionEvent D hDI l p.1 p.2)

lemma newRootNewRootCollision_acceptMass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.acceptedMass B hpos hE D hDI K h l
        (rt.newRootNewRootCollisionEvent D hDI l) ≤
      (Fintype.card (rt.NewRootPairIndex D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let A : ℝ := rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hunion := weighted_biUnion_le w hw
    (Finset.univ : Finset (rt.NewRootPairIndex D))
    (fun p => if p.1 = p.2 then ∅ else rt.newRootPairCollisionEvent D hDI l p.1 p.2)
  have hLHS : rt.acceptedMass B hpos hE D hDI K h l
      (rt.newRootNewRootCollisionEvent D hDI l) =
      ∑ x ∈ rt.newRootNewRootCollisionEvent D hDI l, w x := rfl
  rw [hLHS]
  have hnonnegA : 0 ≤ A := by
    simp only [A]
    unfold acceptedMass
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hκ_nonneg : 0 ≤ κ / B.avgDegree :=
    div_nonneg (le_of_lt hNr.1) (le_of_lt (B.avgDegree_pos hn hE))
  have hterm : ∀ p : rt.NewRootPairIndex D,
      (∑ x ∈ (if p.1 = p.2 then ∅ else
          rt.newRootPairCollisionEvent D hDI l p.1 p.2), w x) ≤
        (κ / B.avgDegree) * A := by
    intro p
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]
      simp only [Finset.sum_empty]
      exact mul_nonneg hκ_nonneg hnonnegA
    · rw [if_neg hp]
      have hpair := rt.newRootPairCollision_acceptMass_le B hpos hE D hDI K h hsupp
        l x0 hx0 p.1 p.2 hp hNr hn
      change rt.acceptedMass B hpos hE D hDI K h l
          (rt.newRootPairCollisionEvent D hDI l p.1 p.2) ≤
        (κ / B.avgDegree) * A
      simpa [A] using hpair
  have hsum : (∑ p : rt.NewRootPairIndex D,
      (∑ x ∈ (if p.1 = p.2 then ∅ else
          rt.newRootPairCollisionEvent D hDI l p.1 p.2), w x)) ≤
      ∑ p : rt.NewRootPairIndex D, (κ / B.avgDegree) * A := by
    apply Finset.sum_le_sum
    intro p _
    exact hterm p
  have hcard : (∑ p : rt.NewRootPairIndex D, (κ / B.avgDegree) * A) =
      (Fintype.card (rt.NewRootPairIndex D) : ℝ) * (κ / B.avgDegree) * A := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc
    ∑ x ∈ rt.newRootNewRootCollisionEvent D hDI l, w x
        ≤ ∑ p : rt.NewRootPairIndex D,
            (∑ x ∈ (if p.1 = p.2 then ∅ else
                rt.newRootPairCollisionEvent D hDI l p.1 p.2), w x) := hunion
    _ ≤ ∑ p : rt.NewRootPairIndex D, (κ / B.avgDegree) * A := hsum
    _ = (Fintype.card (rt.NewRootPairIndex D) : ℝ) * (κ / B.avgDegree) * A := hcard

lemma phaseFiber_newRootBlock_mass_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r : ↥(rt.Rset D)) (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U)
    (G : (↥rt.I → U) → ℝ) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1 *
        (if rt.rootDBlocks D ω.2 r = g0 then 1 else 0))
    = (rt.blockDist B hpos D K x0 (Sum.inr r)).mass g0 *
        (∑ ω ∈ rt.phaseFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1) := by
  let Afun : (↥rt.I → U) → ℝ := fun x =>
    rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun : (↥rt.I → U) → ℝ := fun x =>
    (rt.blockDist B hpos D K x (Sum.inr r)).mass g0
  let Cfun : (↥rt.I → U) → ℝ := fun x =>
    ∏ J : ↥(rt.components D),
      (rt.innerMassJ B J.1 x *
        (rt.blockDist B hpos D K x (Sum.inl J)).mass
          (rt.lRootBlock D hDI l J))
  rw [rt.sum_phaseFiber D hDI l (fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1 *
      (if rt.rootDBlocks D ω.2 r = g0 then 1 else 0))]
  conv_rhs =>
    rw [rt.sum_phaseFiber D hDI l (fun ω =>
      (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1)]
  simp only [Prod.fst, Prod.snd]
  have hLHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x *
          (if rt.rootDBlocks D w r = g0 then 1 else 0))
      = G x * (Afun x * Bfun x * Cfun x) := by
    intro x _
    have hroot : (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
          (if rt.rootDBlocks D w r = g0 then 1 else 0))
        = ∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r = g0 then
            (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hz : rt.rootDBlocks D w r = g0 <;> simp [hz]
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x *
          (if rt.rootDBlocks D w r = g0 then 1 else 0))
        = G x * (∑ w ∈ rt.rootFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
            (if rt.rootDBlocks D w r = g0 then 1 else 0)) from ?_]
    · rw [hroot, rt.sum_rootFiber_phaseMass_fix B hpos hE D hDI K l x r g0]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
  have hRHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x)
      = G x * (Afun x * Cfun x) := by
    intro x _
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x)
        = G x * (∑ w ∈ rt.rootFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w)) from ?_]
    · rw [rt.sum_rootFiber_phaseMass B hpos hE D hDI K l x]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
  have hLHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x *
          (if rt.rootDBlocks D w r = g0 then 1 else 0))
      = ∑ x ∈ rt.innerFiber D hDI l, G x * (Afun x * Bfun x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hLHS_inner x hx
  have hRHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x)
      = ∑ x ∈ rt.innerFiber D hDI l, G x * (Afun x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hRHS_inner x hx
  rw [hLHS_outer]
  conv_rhs => rw [hRHS_outer]
  have hA : ∀ x ∈ rt.innerFiber D hDI l, Afun x = Afun x0 := by
    intro x hx
    simp only [Afun]
    rw [rt.innerMassD_eq_on_innerFiber B hx hx0]
  have hB : ∀ x ∈ rt.innerFiber D hDI l, Bfun x = Bfun x0 := by
    intro x hx
    simp only [Bfun]
    rw [rt.blockDist_inr_eq_on_innerFiber B hpos D hDI K l hx hx0 r g0]
  calc
    (∑ x ∈ rt.innerFiber D hDI l, G x * (Afun x * Bfun x * Cfun x))
        = ∑ x ∈ rt.innerFiber D hDI l,
            G x * (Afun x0 * Bfun x0 * Cfun x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx, hB x hx]
    _ = Afun x0 * Bfun x0 *
          (∑ x ∈ rt.innerFiber D hDI l, G x * Cfun x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun x0 * (Afun x0 *
          (∑ x ∈ rt.innerFiber D hDI l, G x * Cfun x)) := by
          ring
    _ = Bfun x0 * (∑ x ∈ rt.innerFiber D hDI l,
          G x * (Afun x0 * Cfun x)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun x0 * (∑ x ∈ rt.innerFiber D hDI l,
          G x * (Afun x * Cfun x)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx]

lemma phaseFiber_newRootBlock_mass_eq₂ (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (g1 : ↥(rt.rootBlockIndex D (Sum.inr r1)) → U)
    (g2 : ↥(rt.rootBlockIndex D (Sum.inr r2)) → U)
    (G : (↥rt.I → U) → ℝ) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1 *
        (if rt.rootDBlocks D ω.2 r1 = g1 ∧ rt.rootDBlocks D ω.2 r2 = g2
          then 1 else 0))
    = (rt.blockDist B hpos D K x0 (Sum.inr r1)).mass g1 *
        (rt.blockDist B hpos D K x0 (Sum.inr r2)).mass g2 *
        (∑ ω ∈ rt.phaseFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1) := by
  let Afun : (↥rt.I → U) → ℝ := fun x =>
    rt.innerMassD B D x / (ecard B.G : ℝ)
  let Bfun1 : (↥rt.I → U) → ℝ := fun x =>
    (rt.blockDist B hpos D K x (Sum.inr r1)).mass g1
  let Bfun2 : (↥rt.I → U) → ℝ := fun x =>
    (rt.blockDist B hpos D K x (Sum.inr r2)).mass g2
  let Cfun : (↥rt.I → U) → ℝ := fun x =>
    ∏ J : ↥(rt.components D),
      (rt.innerMassJ B J.1 x *
        (rt.blockDist B hpos D K x (Sum.inl J)).mass
          (rt.lRootBlock D hDI l J))
  rw [rt.sum_phaseFiber D hDI l (fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1 *
      (if rt.rootDBlocks D ω.2 r1 = g1 ∧ rt.rootDBlocks D ω.2 r2 = g2
        then 1 else 0))]
  conv_rhs =>
    rw [rt.sum_phaseFiber D hDI l (fun ω =>
      (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1)]
  simp only [Prod.fst, Prod.snd]
  have hLHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x *
          (if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
            then 1 else 0))
      = G x * (Afun x * Bfun1 x * Bfun2 x * Cfun x) := by
    intro x _
    have hroot : (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
          (if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
            then 1 else 0))
        = ∑ w ∈ rt.rootFiber D hDI l,
          if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2 then
            (rt.innerPhaseLaw B hpos hE D K).mass (x, w) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hz : rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
      <;> simp [hz]
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x *
          (if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
            then 1 else 0))
        = G x * (∑ w ∈ rt.rootFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w) *
            (if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
              then 1 else 0)) from ?_]
    · rw [hroot, rt.sum_rootFiber_phaseMass_fix₂ B hpos hE D hDI K l x
        r1 r2 h12 g1 g2]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
  have hRHS_inner : ∀ x ∈ rt.innerFiber D hDI l,
      (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x)
      = G x * (Afun x * Cfun x) := by
    intro x _
    rw [show (∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x)
        = G x * (∑ w ∈ rt.rootFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass (x, w)) from ?_]
    · rw [rt.sum_rootFiber_phaseMass B hpos hE D hDI K l x]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
  have hLHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x *
          (if rt.rootDBlocks D w r1 = g1 ∧ rt.rootDBlocks D w r2 = g2
            then 1 else 0))
      = ∑ x ∈ rt.innerFiber D hDI l,
          G x * (Afun x * Bfun1 x * Bfun2 x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hLHS_inner x hx
  have hRHS_outer : (∑ x ∈ rt.innerFiber D hDI l,
      ∑ w ∈ rt.rootFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass (x, w) * G x)
      = ∑ x ∈ rt.innerFiber D hDI l, G x * (Afun x * Cfun x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hRHS_inner x hx
  rw [hLHS_outer]
  conv_rhs => rw [hRHS_outer]
  have hA : ∀ x ∈ rt.innerFiber D hDI l, Afun x = Afun x0 := by
    intro x hx
    simp only [Afun]
    rw [rt.innerMassD_eq_on_innerFiber B hx hx0]
  have hB1 : ∀ x ∈ rt.innerFiber D hDI l, Bfun1 x = Bfun1 x0 := by
    intro x hx
    simp only [Bfun1]
    rw [rt.blockDist_inr_eq_on_innerFiber B hpos D hDI K l hx hx0 r1 g1]
  have hB2 : ∀ x ∈ rt.innerFiber D hDI l, Bfun2 x = Bfun2 x0 := by
    intro x hx
    simp only [Bfun2]
    rw [rt.blockDist_inr_eq_on_innerFiber B hpos D hDI K l hx hx0 r2 g2]
  calc
    (∑ x ∈ rt.innerFiber D hDI l,
        G x * (Afun x * Bfun1 x * Bfun2 x * Cfun x))
        = ∑ x ∈ rt.innerFiber D hDI l,
            G x * (Afun x0 * Bfun1 x0 * Bfun2 x0 * Cfun x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx, hB1 x hx, hB2 x hx]
    _ = Afun x0 * Bfun1 x0 * Bfun2 x0 *
          (∑ x ∈ rt.innerFiber D hDI l, G x * Cfun x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun1 x0 * Bfun2 x0 * (Afun x0 *
          (∑ x ∈ rt.innerFiber D hDI l, G x * Cfun x)) := by
          ring
    _ = Bfun1 x0 * Bfun2 x0 * (∑ x ∈ rt.innerFiber D hDI l,
          G x * (Afun x0 * Cfun x)) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = Bfun1 x0 * Bfun2 x0 * (∑ x ∈ rt.innerFiber D hDI l,
          G x * (Afun x * Cfun x)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [hA x hx]

lemma phaseFiber_newRootBlock_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r : ↥(rt.Rset D)) (g0 : ↥(rt.rootBlockIndex D (Sum.inr r)) → U)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l
        ((rt.phaseFiber D hDI l).filter (fun ω => rt.rootDBlocks D ω.2 r = g0)) /
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
      ≤ κ / B.avgDegree := by
  rw [rt.acceptedMass_newRootBlock_eq B hpos hE D hDI K h l x0 hx0 r g0]
  exact (div_le_iff₀ hAcc).mpr
    (mul_le_mul_of_nonneg_right
      (rt.blockDist_inr_mass_le B hpos D K x0 r hNr hn g0) (le_of_lt hAcc))

lemma acceptedMass_pairEvent_eq_sum (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J J' : ↥(rt.components D)) (v : ↥J.1) (v' : ↥J'.1) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.pairEvent D hDI l J J' v v') =
      ∑ a : U, rt.acceptedMass B hpos hE D hDI K h l
        (rt.pairAtomEvent D hDI l J J' v v' a) := by
  classical
  unfold acceptedMass
  rw [rt.pairEvent_eq_biUnion D hDI l J J' v v']
  have hdisj : (↑(Finset.univ : Finset U) : Set U).PairwiseDisjoint
      (fun a => rt.pairAtomEvent D hDI l J J' v v' a) := by
    intro a _ b _ hne
    exact rt.pairAtomEvent_disjoint hne
  rw [Finset.sum_biUnion hdisj]

lemma innerWeight_pos (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (f : ↥rt.I → U) (z : ↥rt.I) :
    0 < rt.innerWeight B f z := by
  unfold innerWeight
  apply zpow_pos
  exact_mod_cast hpos (f z)

lemma innerMassJ_nonneg (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (J : Finset V) (f : ↥rt.I → U) :
    0 ≤ rt.innerMassJ B J f := by
  classical
  unfold innerMassJ
  split_ifs with hc
  · apply Finset.prod_nonneg
    intro z _
    exact (rt.innerWeight_pos B hpos f z).le
  · exact le_rfl

lemma innerMassD_nonneg (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (f : ↥rt.I → U) :
    0 ≤ rt.innerMassD B D f := by
  classical
  unfold innerMassD
  split_ifs with hc
  · apply Finset.prod_nonneg
    intro z _
    exact (rt.innerWeight_pos B hpos f z).le
  · exact le_rfl

lemma localPhaseWeight_nonneg (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U) :
    0 ≤ rt.localPhaseWeight B hpos D hDI K l J zJ := by
  unfold localPhaseWeight
  apply mul_nonneg
  · exact rt.innerMassJ_nonneg B hpos J.1 _
  · exact (K J.1 zJ).nonneg (rt.lRootJ D hDI l J)

lemma condExpect_phaseFiber_eq_localRatio (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D))
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l)) :
    (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)) =
      (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) /
        (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let F := rt.phaseFiber D hDI l
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  have hFne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : p.prob F = 0 := by simp [FinProb.prob, h]
    linarith
  obtain ⟨ω0, hω0⟩ := hFne
  have hx0 : ω0.1 ∈ rt.innerFiber D hDI l := by
    change ω0 ∈ rt.phaseFiber D hDI l at hω0
    rw [rt.phaseFiber_eq_product] at hω0
    exact (Finset.mem_product.mp hω0).1
  let A : ℝ := rt.innerMassD B D ω0.1 / (ecard B.G : ℝ)
  let S : (J' : ↥(rt.components D)) → ℝ := fun J' =>
    ∑ zJ' : ↥J'.1 → U, rt.localPhaseWeight B hpos D hDI K l J' zJ'
  let Q : ℝ := ∑ zJ : ↥J.1 → U,
    rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ
  let Ftest : (J' : ↥(rt.components D)) → (↥J'.1 → U) → ℝ :=
    fun J' zJ' => if hJ' : J' = J then rt.localTest h D hDI l J (hJ' ▸ zJ') else 1
  have hDen : (∑ ω ∈ F, p.mass ω) = A * ∏ J', S J' := by
    have h := rt.phaseFiber_mass_factor B hpos hE D hDI K l ω0.1 hx0
    simpa [F, p, A, S] using h
  have hFpos : 0 < ∑ ω ∈ F, p.mass ω := by
    simpa [F, p, FinProb.prob] using hF
  have hA0 : 0 ≤ A := by
    simp only [A]
    exact div_nonneg (rt.innerMassD_nonneg B hpos D _) (Nat.cast_nonneg _)
  have hS0 : ∀ J', 0 ≤ S J' := by
    intro J'
    simp only [S]
    apply Finset.sum_nonneg
    intro zJ' _
    exact rt.localPhaseWeight_nonneg B hpos D hDI K l J' zJ'
  have hProdNe : A * ∏ J', S J' ≠ 0 := by
    intro hzero
    have : ∑ ω ∈ F, p.mass ω = 0 := by rw [hDen, hzero]
    linarith
  have hAne : A ≠ 0 := by
    intro hA
    apply hProdNe
    rw [hA, zero_mul]
  have hProdNe' : (∏ J', S J') ≠ 0 := by
    intro hSprod
    apply hProdNe
    rw [hSprod, mul_zero]
  have hsplit : (∏ J', S J') = S J *
      ∏ J' : {J' : ↥(rt.components D) // J' ≠ J}, S J'.1 :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun J' => S J') J
  have hSne : S J ≠ 0 := by
    intro hSJ
    apply hProdNe'
    rw [hsplit, hSJ, zero_mul]
  have hOtherNe : (∏ J' : {J' : ↥(rt.components D) // J' ≠ J}, S J'.1) ≠ 0 := by
    intro hOther
    apply hProdNe'
    rw [hsplit, hOther, mul_zero]
  have hNum : (∑ ω ∈ F, p.mass ω *
        h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)) =
      A * ∏ J' : ↥(rt.components D), (∑ zJ' : ↥J'.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J' zJ' * Ftest J' zJ') := by
    have hgen := rt.phaseFiber_mass_factor_prod B hpos hE D hDI K l Ftest ω0.1 hx0
    rw [← hgen]
    apply Finset.sum_congr rfl
    intro ω hω
    have hobs := rt.localObservable_eq_localTest hω J h
    rw [hobs]
    rw [Fintype.prod_eq_single J (fun J' hne => by simp [Ftest, hne])]
    have hFtest : Ftest J ((e ω.1).2 J) =
        rt.localTest h D hDI l J ((e ω.1).2 J) := by
      simp [Ftest]
    rw [hFtest]
  have hprodQ : (∏ J' : ↥(rt.components D), (∑ zJ' : ↥J'.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J' zJ' * Ftest J' zJ')) =
      Q * ∏ J' : {J' : ↥(rt.components D) // J' ≠ J}, S J'.1 := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne
      (fun J' : ↥(rt.components D) => ∑ zJ' : ↥J'.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J' zJ' * Ftest J' zJ') J]
    congr 1
    · simp [Q, Ftest]
    · apply Finset.prod_congr rfl
      intro J' _
      have hne : J'.1 ≠ J := J'.2
      simp [Ftest, hne, S]
  unfold FinProb.condExpect
  change (∑ ω ∈ F, p.mass ω *
        h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)) / p.prob F = Q / S J
  rw [show p.prob F = ∑ ω ∈ F, p.mass ω from rfl]
  rw [hNum, hDen, hsplit, hprodQ]
  field_simp [hAne, hSne, hOtherNe]

lemma fiber_numerator_eq_ratio_mul_denominator (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
        (rt.innerPhaseLaw B hpos hE D K).mass ω *
          h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)) =
      ((∑ zJ : ↥J.1 → U,
          rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) /
        (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)) *
        (∑ ω ∈ rt.phaseFiber D hDI l,
          (rt.innerPhaseLaw B hpos hE D K).mass ω) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  by_cases hF : 0 < p.prob (rt.phaseFiber D hDI l)
  · have hce := rt.condExpect_phaseFiber_eq_localRatio B hpos hE D hDI K h l J hF
    rw [FinProb.condExpect, div_eq_iff (ne_of_gt hF)] at hce
    simpa [p, FinProb.prob] using hce
  · have hprob0 : p.prob (rt.phaseFiber D hDI l) = 0 := by
      have hnonneg : 0 ≤ p.prob (rt.phaseFiber D hDI l) := p.prob_nonneg _
      exact le_antisymm (le_of_not_gt hF) hnonneg
    have hsum0 : (∑ ω ∈ rt.phaseFiber D hDI l, p.mass ω) = 0 := by
      simpa [FinProb.prob] using hprob0
    have hmass0 : ∀ ω ∈ rt.phaseFiber D hDI l, p.mass ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => p.nonneg ω)).mp hsum0
    have hnum0 : (∑ ω ∈ rt.phaseFiber D hDI l, p.mass ω *
          h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)) = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      rw [hmass0 ω hω, zero_mul]
    rw [hnum0, hsum0, mul_zero]

lemma localPhaseWeight_eq_of_local_data (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l l' : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D))
    (hW : rt.lRootJ D hDI l J = rt.lRootJ D hDI l' J)
    (hB : rt.lLocalB D hDI l J = rt.lLocalB D hDI l' J)
    (zJ : ↥J.1 → U) :
    rt.localPhaseWeight B hpos D hDI K l J zJ =
      rt.localPhaseWeight B hpos D hDI K l' J zJ := by
  classical
  unfold localPhaseWeight
  have hinner : rt.innerMassJ B J.1 (rt.extendInner D hDI l J zJ) =
      rt.innerMassJ B J.1 (rt.extendInner D hDI l' J zJ) := by
    apply rt.innerMassJ_eq_of_eq_on B
    · intro z hz
      have h1 := rt.extendInner_apply_J D hDI l J zJ ⟨z.1, hz⟩
      have h2 := rt.extendInner_apply_J D hDI l' J zJ ⟨z.1, hz⟩
      rw [h1, h2]
    · intro z hzB
      have hzD : z.1 ∈ D := rt.component_Bset_subset_D J.2 hzB
      have h1 := rt.extendInner_apply_D D hDI l J zJ ⟨z.1, hzD⟩
      have h2 := rt.extendInner_apply_D D hDI l' J zJ ⟨z.1, hzD⟩
      have hb := congrFun hB ⟨z.1, hzB⟩
      rw [h1, h2]
      simpa [lLocalB] using hb
  rw [hinner, hW]

lemma localTest_eq_of_local_data
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (l l' : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D))
    (hW : rt.lRootJ D hDI l J = rt.lRootJ D hDI l' J)
    (hB : rt.lLocalB D hDI l J = rt.lLocalB D hDI l' J)
    (zJ : ↥J.1 → U) :
    rt.localTest h D hDI l J zJ = rt.localTest h D hDI l' J zJ := by
  simp [localTest, hW, hB]

lemma localRatio_eq_of_local_data (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l l' : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D))
    (hW : rt.lRootJ D hDI l J = rt.lRootJ D hDI l' J)
    (hB : rt.lLocalB D hDI l J = rt.lLocalB D hDI l' J) :
    (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) /
        (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) =
      (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l' J zJ * rt.localTest h D hDI l' J zJ) /
        (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l' J zJ) := by
  congr 1
  · apply Finset.sum_congr rfl
    intro zJ _
    rw [rt.localPhaseWeight_eq_of_local_data B hpos D hDI K l l' J hW hB zJ,
      rt.localTest_eq_of_local_data h D hDI l l' J hW hB zJ]
  · apply Finset.sum_congr rfl
    intro zJ _
    rw [rt.localPhaseWeight_eq_of_local_data B hpos D hDI K l l' J hW hB zJ]

noncomputable def localCoords (D : Finset V) (hDI : D ⊆ rt.I)
    (J : ↥(rt.components D)) (wJ : ↥(rt.Rset J.1) → U)
    (xB : ↥(rt.Bset J.1) → U) :
    Finset (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) :=
  Finset.univ.filter (fun l =>
    rt.lRootJ D hDI l J = wJ ∧ rt.lLocalB D hDI l J = xB)

lemma phaseFiber_disjoint {D : Finset V} {hDI : D ⊆ rt.I}
    {l l' : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U} (hne : l ≠ l') :
    Disjoint (rt.phaseFiber D hDI l) (rt.phaseFiber D hDI l') := by
  classical
  rw [Finset.disjoint_left]
  intro ω hω hω'
  exact hne ((rt.mem_phaseFiber.mp hω).symm.trans (rt.mem_phaseFiber.mp hω'))

lemma localEvent_eq_biUnion_phaseFiber (D : Finset V) (hDI : D ⊆ rt.I)
    (J : ↥(rt.components D)) (wJ : ↥(rt.Rset J.1) → U)
    (xB : ↥(rt.Bset J.1) → U) :
    rt.localEvent J.2 wJ xB =
      (rt.localCoords D hDI J wJ xB).biUnion (fun l => rt.phaseFiber D hDI l) := by
  classical
  ext ω
  constructor
  · intro hω
    have hW : rt.localW J.1 ω = wJ := (Finset.mem_filter.mp hω).2.1
    have hB : rt.localB J.1 ω = xB := (Finset.mem_filter.mp hω).2.2
    let l := rt.phaseCoords D hDI ω
    have hmemF : ω ∈ rt.phaseFiber D hDI l := by
      exact rt.mem_phaseFiber.mpr rfl
    have hl : l ∈ rt.localCoords D hDI J wJ xB := by
      unfold localCoords
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      constructor
      · have h := rt.localW_of_phaseFiber hmemF J
        rw [← h, hW]
      · have h := rt.localB_of_phaseFiber hmemF J
        rw [← h, hB]
    exact Finset.mem_biUnion.mpr ⟨l, hl, hmemF⟩
  · intro hω
    rw [Finset.mem_biUnion] at hω
    rcases hω with ⟨l, hl, hmemF⟩
    unfold localCoords at hl
    have hW : rt.localW J.1 ω = wJ := by
      have h := rt.localW_of_phaseFiber hmemF J
      have hlc := (Finset.mem_filter.mp hl).2.1
      rw [h, hlc]
    have hB : rt.localB J.1 ω = xB := by
      have h := rt.localB_of_phaseFiber hmemF J
      have hlc := (Finset.mem_filter.mp hl).2.2
      rw [h, hlc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW, hB⟩

theorem phaseMean_eq_localRatio (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (J : ↥(rt.components D))
    (wJ : ↥(rt.Rset J.1) → U) (xB : ↥(rt.Bset J.1) → U)
    (l0 : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hl0 : l0 ∈ rt.localCoords D hDI J wJ xB)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent J.2 wJ xB)) :
    rt.phaseMean B hpos hE D K h (J := J.1) J.2 wJ xB =
      (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l0 J zJ * rt.localTest h D hDI l0 J zJ) /
        (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l0 J zJ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent J.2 wJ xB
  let f : rt.Sample U → ℝ := fun ω =>
    h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)
  let R : (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) → ℝ := fun l =>
    (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) /
      (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)
  unfold localCoords at hl0
  have hdisj : (↑(rt.localCoords D hDI J wJ xB) :
      Set (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).PairwiseDisjoint
      (fun l => rt.phaseFiber D hDI l) := by
    intro l1 _ l2 _ hne
    exact rt.phaseFiber_disjoint hne
  have hprob_sum : p.prob E =
      ∑ l ∈ rt.localCoords D hDI J wJ xB, p.prob (rt.phaseFiber D hDI l) := by
    unfold E
    rw [rt.localEvent_eq_biUnion_phaseFiber D hDI J wJ xB]
    unfold FinProb.prob
    rw [Finset.sum_biUnion hdisj]
  have hnum_sum : (∑ ω ∈ E, p.mass ω * f ω) =
      ∑ l ∈ rt.localCoords D hDI J wJ xB,
        ∑ ω ∈ rt.phaseFiber D hDI l, p.mass ω * f ω := by
    unfold E
    rw [rt.localEvent_eq_biUnion_phaseFiber D hDI J wJ xB]
    rw [Finset.sum_biUnion hdisj]
  have hfiber : ∀ l ∈ rt.localCoords D hDI J wJ xB,
      (∑ ω ∈ rt.phaseFiber D hDI l, p.mass ω * f ω) =
        R l * (∑ ω ∈ rt.phaseFiber D hDI l, p.mass ω) := by
    intro l hl
    simpa [p, f, R] using
      rt.fiber_numerator_eq_ratio_mul_denominator B hpos hE D hDI K h l J
  have hR : ∀ l ∈ rt.localCoords D hDI J wJ xB, R l = R l0 := by
    intro l hl
    unfold localCoords at hl
    unfold R
    have hW : rt.lRootJ D hDI l J = rt.lRootJ D hDI l0 J := by
      have h1 := (Finset.mem_filter.mp hl).2.1
      have h2 := (Finset.mem_filter.mp hl0).2.1
      rw [h1, h2]
    have hB : rt.lLocalB D hDI l J = rt.lLocalB D hDI l0 J := by
      have h1 := (Finset.mem_filter.mp hl).2.2
      have h2 := (Finset.mem_filter.mp hl0).2.2
      rw [h1, h2]
    exact rt.localRatio_eq_of_local_data B hpos D hDI K h l l0 J hW hB
  have hnum : (∑ ω ∈ E, p.mass ω * f ω) = R l0 * p.prob E := by
    rw [hnum_sum, hprob_sum]
    calc
      (∑ l ∈ rt.localCoords D hDI J wJ xB,
          ∑ ω ∈ rt.phaseFiber D hDI l, p.mass ω * f ω)
          = ∑ l ∈ rt.localCoords D hDI J wJ xB,
              R l0 * p.prob (rt.phaseFiber D hDI l) := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [hfiber l hl, hR l hl]
            rfl
      _ = R l0 * ∑ l ∈ rt.localCoords D hDI J wJ xB,
              p.prob (rt.phaseFiber D hDI l) := by
            rw [Finset.mul_sum]
  unfold phaseMean
  change p.condExpect E f = R l0
  unfold FinProb.condExpect
  change (∑ ω ∈ E, p.mass ω * f ω) / p.prob E = R l0
  rw [hnum]
  have hprobE : p.prob E ≠ 0 := ne_of_gt (by simpa [E, p] using hprob)
  exact mul_div_cancel_right₀ (R l0) hprobE

lemma localEvent_pos_of_phaseMean_ge (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (J : ↥(rt.components D))
    (wJ : ↥(rt.Rset J.1) → U) (xB : ↥(rt.Bset J.1) → U)
    {τ : ℝ} (hτ : 0 < τ)
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h J.2 wJ xB) :
    0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent J.2 wJ xB) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  by_contra hnotpos
  have hzero : p.prob (rt.localEvent J.2 wJ xB) = 0 :=
    le_antisymm (le_of_not_gt hnotpos) (p.prob_nonneg _)
  have hmean0 : rt.phaseMean B hpos hE D K h J.2 wJ xB = 0 := by
    unfold phaseMean
    rw [FinProb.condExpect, hzero]
    simp
  linarith

lemma local_accepted_sum_ge_tau (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (J : ↥(rt.components D))
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (wJ : ↥(rt.Rset J.1) → U) (xB : ↥(rt.Bset J.1) → U)
    (hl : l ∈ rt.localCoords D hDI J wJ xB)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent J.2 wJ xB))
    {τ : ℝ} (hτ : 0 < τ)
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h J.2 wJ xB) :
    τ * (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) ≤
      ∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ *
          rt.localTest h D hDI l J zJ := by
  classical
  let Dsum : ℝ :=
    ∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ
  let Nsum : ℝ :=
    ∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ *
        rt.localTest h D hDI l J zJ
  have hratio : rt.phaseMean B hpos hE D K h J.2 wJ xB = Nsum / Dsum := by
    exact rt.phaseMean_eq_localRatio B hpos hE D hDI K h J wJ xB l hl hprob
  rw [hratio] at hmean
  have hDnonneg : 0 ≤ Dsum := by
    apply Finset.sum_nonneg
    intro zJ _
    exact rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ
  have hDpos : 0 < Dsum := by
    rcases lt_or_eq_of_le hDnonneg with hlt | heq
    · exact hlt
    · exfalso
      have hratio0 : Nsum / Dsum = 0 := by
        rw [← heq]
        simp
      linarith
  exact (le_div_iff₀ hDpos).mp hmean

lemma acceptedMass_phaseFiber_ge_tau_pow (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (ω : rt.Sample U) (hω : ω ∈ rt.phaseFiber D hDI l)
    (hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ) :
    τ ^ (Fintype.card (↥(rt.components D))) *
        (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) ≤
      rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  have hpred : rt.phaseEventPred B hpos hE D hDI K h τ ω :=
    (Finset.mem_filter.mp hωphase).2
  have hmean_all : ∀ J : ↥(rt.components D),
      τ ≤ rt.phaseMean B hpos hE D K h J.2
        (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
    intro J
    have hmeanω : τ ≤ rt.phaseMean B hpos hE D K h J.2
        (rt.localW J.1 ω) (rt.localB J.1 ω) := hpred.2 J.1 J.2
    have hW : rt.localW J.1 ω = rt.lRootJ D hDI l J :=
      rt.localW_of_phaseFiber hω J
    have hB : rt.localB J.1 ω = rt.lLocalB D hDI l J :=
      rt.localB_of_phaseFiber hω J
    rwa [hW, hB] at hmeanω
  have hl : ∀ J : ↥(rt.components D),
      l ∈ rt.localCoords D hDI J (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) := by
    intro J
    simp [localCoords]
  have hineq : ∀ J : ↥(rt.components D),
      τ * (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) ≤
        ∑ zJ : ↥J.1 → U,
          rt.localPhaseWeight B hpos D hDI K l J zJ *
            rt.localTest h D hDI l J zJ := by
    intro J
    have hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.localEvent J.2 (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)) :=
      rt.localEvent_pos_of_phaseMean_ge B hpos hE D K h J
        (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) hphase.1 (hmean_all J)
    exact rt.local_accepted_sum_ge_tau B hpos hE D hDI K h J l
      (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) (hl J) hprob
      hphase.1 (hmean_all J)
  have hprod_le :
      (∏ J : ↥(rt.components D),
          τ * (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)) ≤
        ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U,
            rt.localPhaseWeight B hpos D hDI K l J zJ *
              rt.localTest h D hDI l J zJ) := by
    classical
    have hsupp := hphase.2.2.2.1
    have htest_nonneg : ∀ (J : ↥(rt.components D)) (zJ : ↥J.1 → U),
        0 ≤ rt.localTest h D hDI l J zJ := by
      intro J zJ
      unfold localTest
      exact (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J)
        (rt.lLocalB D hDI l J)).1
    let f : ↥(rt.components D) → ℝ := fun J =>
      τ * (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)
    let g : ↥(rt.components D) → ℝ := fun J =>
      ∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ *
          rt.localTest h D hDI l J zJ
    change (∏ J, f J) ≤ ∏ J, g J
    refine Finset.induction_on (Finset.univ : Finset (↥(rt.components D)))
      ?base ?step
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      apply mul_le_mul
      · exact hineq a
      · exact ih
      · exact Finset.prod_nonneg fun J _ =>
          mul_nonneg (le_of_lt hphase.1)
            (Finset.sum_nonneg fun zJ _ =>
              rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ)
      · exact Finset.sum_nonneg fun zJ _ =>
          mul_nonneg (rt.localPhaseWeight_nonneg B hpos D hDI K l a zJ)
            (htest_nonneg a zJ)
  have hprod_eq :
      τ ^ s *
          (∏ J : ↥(rt.components D),
            (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)) =
        ∏ J : ↥(rt.components D),
          τ * (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) := by
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_const, s]
  have hA_nonneg : 0 ≤ rt.innerMassD B D x0 / (ecard B.G : ℝ) := by
    apply div_nonneg (rt.innerMassD_nonneg B hpos D x0)
    exact le_of_lt (by exact_mod_cast hE : (0 : ℝ) < (ecard B.G : ℝ))
  rw [rt.acceptedMass_phaseFiber_factor B hpos hE D hDI K h l x0 hx0,
    rt.phaseFiber_prob_factor B hpos hE D hDI K l x0 hx0]
  calc
    τ ^ s * ((rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
        ∏ J : ↥(rt.components D),
          (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ))
        = (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
            (τ ^ s * ∏ J : ↥(rt.components D),
              (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)) := by
          ring
    _ = (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          (∏ J : ↥(rt.components D),
            τ * (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)) := by
          rw [hprod_eq]
    _ ≤ (rt.innerMassD B D x0 / (ecard B.G : ℝ)) *
          (∏ J : ↥(rt.components D),
            (∑ zJ : ↥J.1 → U,
              rt.localPhaseWeight B hpos D hDI K l J zJ *
                rt.localTest h D hDI l J zJ)) := by
          exact mul_le_mul_of_nonneg_left hprod_le hA_nonneg

lemma phaseAtom_bound_ratio (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB)
    (v : ↥J) (a : U) :
    (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) ≤
      (δ / τ) * rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB := by
  classical
  rcases hphase with ⟨hτpos, hc0pos, hδnonneg, hsupp, hatom_phase, hc0le⟩
  have hatom := hatom_phase J hJ wJ xB hprob v a
  have hratio_nonneg : 0 ≤ δ / τ := div_nonneg hδnonneg (le_of_lt hτpos)
  have hstep : δ ≤ (δ / τ) * rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB := by
    calc
      δ = (δ / τ) * τ := (div_mul_cancel₀ δ (ne_of_gt hτpos)).symm
      _ ≤ (δ / τ) * rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB :=
        mul_le_mul_of_nonneg_left hmean hratio_nonneg
  exact le_trans hatom hstep

lemma phaseFiber_condExpect_prod (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (F : (J : ↥(rt.components D)) → (↥J.1 → U) → ℝ)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l)) :
    (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => ∏ J : ↥(rt.components D),
        F J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) =
      ∏ J : ↥(rt.components D),
        (∑ zJ : ↥J.1 → U,
          rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ) /
        (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let Fl := rt.phaseFiber D hDI l
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  have hFne : Fl.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : p.prob Fl = 0 := by simp [FinProb.prob, h]
    linarith
  obtain ⟨ω0, hω0⟩ := hFne
  have hx0 : ω0.1 ∈ rt.innerFiber D hDI l := by
    change ω0 ∈ rt.phaseFiber D hDI l at hω0
    rw [rt.phaseFiber_eq_product] at hω0
    exact (Finset.mem_product.mp hω0).1
  let A : ℝ := rt.innerMassD B D ω0.1 / (ecard B.G : ℝ)
  let N : ℝ := ∏ J : ↥(rt.components D), ∑ zJ : ↥J.1 → U,
    rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ
  let D' : ℝ := ∏ J : ↥(rt.components D), ∑ zJ : ↥J.1 → U,
    rt.localPhaseWeight B hpos D hDI K l J zJ
  have hNum : (∑ ω ∈ Fl, p.mass ω * ∏ J : ↥(rt.components D), F J ((e ω.1).2 J)) =
      A * N := by
    simpa [p, Fl, A, N, e, D'] using
      rt.phaseFiber_mass_factor_prod B hpos hE D hDI K l F ω0.1 hx0
  have hDen : (∑ ω ∈ Fl, p.mass ω) = A * D' := by
    simpa [p, Fl, A, D'] using
      rt.phaseFiber_mass_factor B hpos hE D hDI K l ω0.1 hx0
  have hDenPos : 0 < A * D' := by
    rw [← hDen]
    simpa [p, Fl, FinProb.prob] using hF
  have hADne : A * D' ≠ 0 := ne_of_gt hDenPos
  have hAD : A ≠ 0 ∧ D' ≠ 0 := mul_ne_zero_iff.mp hADne
  have hNumL : (∑ ω ∈ Fl, p.mass ω * (fun ω =>
      ∏ J : ↥(rt.components D), F J ((e ω.1).2 J)) ω) = A * N := by
    simpa using hNum
  unfold FinProb.condExpect
  change (∑ a ∈ Fl, p.mass a * (fun ω => ∏ J : ↥(rt.components D),
      F J ((e ω.1).2 J)) a) / p.prob Fl =
    ∏ J : ↥(rt.components D),
      (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * F J zJ) /
      (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ)
  rw [show p.prob Fl = ∑ a ∈ Fl, p.mass a from rfl, hNumL, hDen,
    Finset.prod_div_distrib]
  field_simp [hAD.1, hAD.2]
  exact (mul_div_cancel_left₀ (a := D') N hAD.2).symm

lemma phaseFiber_accepted_ratio (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (F : (J : ↥(rt.components D)) → (↥J.1 → U) → ℝ)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hZ : ∀ J : ↥(rt.components D),
      (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) ≠ 0)
    (hT : ∀ J : ↥(rt.components D),
      (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) ≠ 0) :
    ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ J : ↥(rt.components D),
          rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) *
            F J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J))) /
      ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ J : ↥(rt.components D),
          rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)))
    = ∏ J : ↥(rt.components D),
        (∑ zJ : ↥J.1 → U,
          rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ * F J zJ) /
        (∑ zJ : ↥J.1 → U,
          rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) := by
  classical
  let Z : (J : ↥(rt.components D)) → ℝ := fun J =>
    ∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ
  let T : (J : ↥(rt.components D)) → ℝ := fun J =>
    ∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ
  let A : (J : ↥(rt.components D)) → ℝ := fun J =>
    ∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ * F J zJ
  have hNum : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => ∏ J : ↥(rt.components D),
        rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) *
          F J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) =
      ∏ J : ↥(rt.components D), A J / Z J := by
    have h := rt.phaseFiber_condExpect_prod B hpos hE D hDI K l
      (fun J zJ => rt.localTest h D hDI l J zJ * F J zJ) hF
    simpa [A, Z, mul_assoc, mul_left_comm, mul_comm] using h
  have hDen : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => ∏ J : ↥(rt.components D),
        rt.localTest h D hDI l J ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) =
      ∏ J : ↥(rt.components D), T J / Z J := by
    have h := rt.phaseFiber_condExpect_prod B hpos hE D hDI K l
      (fun J zJ => rt.localTest h D hDI l J zJ) hF
    simpa [T, Z] using h
  have hZprod : (∏ J : ↥(rt.components D), Z J) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro J _
    exact hZ J
  have hTprod : (∏ J : ↥(rt.components D), T J) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro J _
    exact hT J
  have hNumZ : (∏ J : ↥(rt.components D), A J / Z J) =
      (∏ J : ↥(rt.components D), A J) / (∏ J : ↥(rt.components D), Z J) := by
    rw [Finset.prod_div_distrib]
  have hDenZ : (∏ J : ↥(rt.components D), T J / Z J) =
      (∏ J : ↥(rt.components D), T J) / (∏ J : ↥(rt.components D), Z J) := by
    rw [Finset.prod_div_distrib]
  have hRHS : (∏ J : ↥(rt.components D), A J / T J) =
      (∏ J : ↥(rt.components D), A J) / (∏ J : ↥(rt.components D), T J) := by
    rw [Finset.prod_div_distrib]
  rw [hNum, hDen, hNumZ, hDenZ, hRHS]
  field_simp [hZprod, hTprod]

lemma phaseAtom_ratio_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB)
    (v : ↥J) (a : U) :
    (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) /
      rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB ≤ δ / τ := by
  have hτpos : 0 < τ := hphase.1
  have hmean_pos : 0 < rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB :=
    lt_of_lt_of_le hτpos hmean
  exact (div_le_iff₀ hmean_pos).mpr
    (rt.phaseAtom_bound_ratio B hpos hE D hDI K h δ τ c0 hphase hJ wJ xB hprob hmean v a)

noncomputable def atomTest
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) → (↥(rt.Bset J) → U) → ℝ)
    (J0 : Finset V) (v : V) (hv : v ∈ J0) (a : U) :
    (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) → (↥(rt.Bset J) → U) → ℝ :=
  fun J xJ wJ xB =>
    if hJ : J = J0 then
      h J xJ wJ xB * (if xJ ⟨v, hJ.symm ▸ hv⟩ = a then 1 else 0)
    else 0

lemma atomTest_apply_self
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (J0 : Finset V) (v : V) (hv : v ∈ J0) (a : U)
    (xJ : ↥J0 → U) (wJ : ↥(rt.Rset J0) → U) (xB : ↥(rt.Bset J0) → U) :
    rt.atomTest h J0 v hv a J0 xJ wJ xB =
      h J0 xJ wJ xB * (if xJ ⟨v, hv⟩ = a then 1 else 0) := by
  simp [atomTest]

lemma localAtom_weight_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hl : l ∈ rt.localCoords D hDI ⟨J, hJ⟩ wJ xB)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB)
    (v : ↥J) (a : U) :
    (∑ zJ : ↥J → U,
      rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ *
        (rt.localTest h D hDI l ⟨J, hJ⟩ zJ *
          (if zJ v = a then 1 else 0))) ≤
      (δ / τ) * (∑ zJ : ↥J → U,
        rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ *
          rt.localTest h D hDI l ⟨J, hJ⟩ zJ) := by
  classical
  let g := rt.atomTest h J v.1 v.2 a
  let Z : ℝ := ∑ zJ : ↥J → U,
    rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ
  let Ng : ℝ := ∑ zJ : ↥J → U,
    rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ *
      (rt.localTest h D hDI l ⟨J, hJ⟩ zJ *
        (if zJ v = a then 1 else 0))
  let Nh : ℝ := ∑ zJ : ↥J → U,
    rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ *
      rt.localTest h D hDI l ⟨J, hJ⟩ zJ
  have hZnonneg : 0 ≤ Z := by
    simp only [Z]
    apply Finset.sum_nonneg
    intro zJ _
    exact rt.localPhaseWeight_nonneg B hpos D hDI K l ⟨J, hJ⟩ zJ
  have hLocalG : ∀ zJ : ↥J → U,
      rt.localTest g D hDI l ⟨J, hJ⟩ zJ =
        rt.localTest h D hDI l ⟨J, hJ⟩ zJ *
          (if zJ v = a then 1 else 0) := by
    intro zJ
    unfold localTest
    change rt.atomTest h J v.1 v.2 a J zJ
        (rt.lRootJ D hDI l ⟨J, hJ⟩) (rt.lLocalB D hDI l ⟨J, hJ⟩) =
      h J zJ (rt.lRootJ D hDI l ⟨J, hJ⟩) (rt.lLocalB D hDI l ⟨J, hJ⟩) *
        (if zJ v = a then 1 else 0)
    rw [rt.atomTest_apply_self]
  have hLHS : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) =
      (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => g J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) := by
    apply condExpect_congr
    intro ω _
    change h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0) =
      rt.atomTest h J v.1 v.2 a J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)
    rw [rt.atomTest_apply_self]
  have hg : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
      (fun ω => g J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) = Ng / Z := by
    have h := rt.phaseMean_eq_localRatio B hpos hE D hDI K g ⟨J, hJ⟩ wJ xB l hl hprob
    change rt.phaseMean B hpos hE D K g (J := J) hJ wJ xB = Ng / Z
    rw [h]
    congr 1
    simp only [Ng]
    apply Finset.sum_congr rfl
    intro zJ _
    rw [hLocalG zJ]
  have hh : rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB = Nh / Z := by
    have h := rt.phaseMean_eq_localRatio B hpos hE D hDI K h ⟨J, hJ⟩ wJ xB l hl hprob
    simpa [Nh, Z] using h
  change Ng ≤ (δ / τ) * Nh
  have hbound : Ng / Z ≤ (δ / τ) * (Nh / Z) := by
    have hatom := rt.phaseAtom_bound_ratio B hpos hE D hDI K h δ τ c0
      hphase hJ wJ xB hprob hmean v a
    rw [hLHS, hg, hh] at hatom
    exact hatom
  by_cases hZ0 : Z = 0
  · have hZ0' : (∑ zJ : ↥J → U,
        rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ) = 0 := by
      simpa [Z] using hZ0
    have hLzero : ∀ zJ : ↥J → U,
        rt.localPhaseWeight B hpos D hDI K l ⟨J, hJ⟩ zJ = 0 := by
      intro zJ
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun zJ _ => rt.localPhaseWeight_nonneg B hpos D hDI K l ⟨J, hJ⟩ zJ)).mp hZ0'
        zJ (Finset.mem_univ zJ)
    have hNg0 : Ng = 0 := by
      simp only [Ng]
      apply Finset.sum_eq_zero
      intro zJ _
      rw [hLzero zJ, zero_mul]
    have hNh0 : Nh = 0 := by
      simp only [Nh]
      apply Finset.sum_eq_zero
      intro zJ _
      rw [hLzero zJ, zero_mul]
    rw [hNg0, hNh0, mul_zero]
  · have hZpos : 0 < Z := lt_of_le_of_ne hZnonneg (Ne.symm hZ0)
    have hmult := hbound
    rw [← mul_div_assoc] at hmult
    have hmul := (div_le_div_iff₀ hZpos hZpos).mp hmult
    have hNg : Ng ≤ (δ / τ) * Nh :=
      (mul_le_mul_iff_of_pos_right hZpos).mp hmul
    exact hNg

noncomputable def localTotal (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) : ℝ :=
  ∑ zJ : ↥J.1 → U,
    rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ

noncomputable def localAtom (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U) : ℝ :=
  ∑ zJ : ↥J.1 → U,
    rt.localPhaseWeight B hpos D hDI K l J zJ *
      (rt.localTest h D hDI l J zJ * (if zJ v = a then 1 else 0))

lemma localAtom_nonneg (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U) :
    0 ≤ rt.localAtom B hpos D hDI K h l J v a := by
  classical
  unfold localAtom
  apply Finset.sum_nonneg
  intro zJ _
  apply mul_nonneg
  · exact rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ
  · apply mul_nonneg
    · exact (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).1
    · split_ifs <;> norm_num

lemma localAtom_sum_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) :
    (∑ a : U, rt.localAtom B hpos D hDI K h l J v a) =
      rt.localTotal B hpos D hDI K h l J := by
  classical
  unfold localAtom localTotal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro zJ _
  have hsum1 : (∑ a : U, (if zJ v = a then (1 : ℝ) else 0)) = 1 := by
    simpa using (Fintype.sum_eq_single (zJ v) (fun a ha => by simp [ha]))
  calc
    (∑ a : U, rt.localPhaseWeight B hpos D hDI K l J zJ *
        (rt.localTest h D hDI l J zJ * (if zJ v = a then 1 else 0)))
        = ∑ a : U,
            (rt.localPhaseWeight B hpos D hDI K l J zJ *
              rt.localTest h D hDI l J zJ) *
              (if zJ v = a then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = (rt.localPhaseWeight B hpos D hDI K l J zJ *
          rt.localTest h D hDI l J zJ) *
          ∑ a : U, (if zJ v = a then 1 else 0) := by
          rw [Finset.mul_sum]
    _ = rt.localPhaseWeight B hpos D hDI K l J zJ *
          rt.localTest h D hDI l J zJ := by
          rw [hsum1, mul_one]

lemma localAtom_le_total (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U) :
    rt.localAtom B hpos D hDI K h l J v a ≤ rt.localTotal B hpos D hDI K h l J := by
  classical
  unfold localAtom localTotal
  apply Finset.sum_le_sum
  intro zJ _
  apply mul_le_mul_of_nonneg_left _ (rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ)
  have hh : 0 ≤ rt.localTest h D hDI l J zJ :=
    (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).1
  by_cases hva : zJ v = a
  · simp [hva]
  · simp [hva, hh]

lemma localTotal_nonneg (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) :
    0 ≤ rt.localTotal B hpos D hDI K h l J := by
  classical
  unfold localTotal
  apply Finset.sum_nonneg
  intro zJ _
  exact mul_nonneg (rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ)
    (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).1

lemma localZ_ne_zero_of_total_pos (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D))
    (hTpos : 0 < (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ)) :
    (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) ≠ 0 := by
  intro hZ0
  have hsum0 : (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ) = 0 := hZ0
  have hLzero : ∀ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ = 0 := by
    intro zJ
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun zJ _ => rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ)).mp hsum0
      zJ (Finset.mem_univ zJ)
  have hT0 : (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ) = 0 := by
    apply Finset.sum_eq_zero
    intro zJ _
    rw [hLzero zJ, zero_mul]
  exact (ne_of_gt hTpos) hT0

lemma localAtom_ratio_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hl : l ∈ rt.localCoords D hDI ⟨J, hJ⟩ wJ xB)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB)
    (v : ↥J) (a : U) :
    rt.localAtom B hpos D hDI K h l ⟨J, hJ⟩ v a /
        rt.localTotal B hpos D hDI K h l ⟨J, hJ⟩ ≤ δ / τ := by
  classical
  have hτpos : 0 < τ := hphase.1
  have hδnonneg : 0 ≤ δ := hphase.2.2.1
  have hTnonneg : 0 ≤ rt.localTotal B hpos D hDI K h l ⟨J, hJ⟩ :=
    rt.localTotal_nonneg B hpos D hDI K h
      hphase.2.2.2.1 l ⟨J, hJ⟩
  by_cases hT0 : rt.localTotal B hpos D hDI K h l ⟨J, hJ⟩ = 0
  · have hatom0 : rt.localAtom B hpos D hDI K h l ⟨J, hJ⟩ v a = 0 := by
      apply le_antisymm
      · simpa [hT0] using rt.localAtom_le_total B hpos D hDI K h
          hphase.2.2.2.1 l ⟨J, hJ⟩ v a
      · exact rt.localAtom_nonneg B hpos D hDI K h
          hphase.2.2.2.1 l ⟨J, hJ⟩ v a
    rw [hatom0, hT0]
    have hratio_nonneg : 0 ≤ δ / τ := div_nonneg hδnonneg (le_of_lt hτpos)
    simpa using hratio_nonneg
  · have hTpos : 0 < rt.localTotal B hpos D hDI K h l ⟨J, hJ⟩ :=
      lt_of_le_of_ne hTnonneg (Ne.symm hT0)
    have hatom := rt.localAtom_weight_le B hpos hE D hDI K h δ τ c0
      hphase hJ wJ xB l hl hprob hmean v a
    exact (div_le_iff₀ hTpos).mpr hatom

lemma localCollision_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J J' : ↥(rt.components D))
    (v : ↥J.1) (v' : ↥J'.1) (δ τ : ℝ)
    (hAtomJ : ∀ a : U,
      rt.localAtom B hpos D hDI K h l J v a ≤ δ / τ * rt.localTotal B hpos D hDI K h l J) :
    (∑ a : U,
      rt.localAtom B hpos D hDI K h l J v a *
        rt.localAtom B hpos D hDI K h l J' v' a) ≤
      (δ / τ) * rt.localTotal B hpos D hDI K h l J *
        rt.localTotal B hpos D hDI K h l J' := by
  classical
  have hnonnegJ' : ∀ a : U,
      0 ≤ rt.localAtom B hpos D hDI K h l J' v' a :=
    fun a => rt.localAtom_nonneg B hpos D hDI K h hsupp l J' v' a
  calc
    (∑ a : U, rt.localAtom B hpos D hDI K h l J v a *
        rt.localAtom B hpos D hDI K h l J' v' a)
        ≤ ∑ a : U, (δ / τ * rt.localTotal B hpos D hDI K h l J) *
            rt.localAtom B hpos D hDI K h l J' v' a := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_right (hAtomJ a) (hnonnegJ' a)
    _ = (δ / τ * rt.localTotal B hpos D hDI K h l J) *
          ∑ a : U, rt.localAtom B hpos D hDI K h l J' v' a := by
          rw [Finset.mul_sum]
    _ = (δ / τ * rt.localTotal B hpos D hDI K h l J) *
          rt.localTotal B hpos D hDI K h l J' := by
          rw [rt.localAtom_sum_eq B hpos D hDI K h l J' v']
    _ = (δ / τ) * rt.localTotal B hpos D hDI K h l J *
          rt.localTotal B hpos D hDI K h l J' := by
          ring

noncomputable def collisionTest (D : Finset V) (J J' : ↥(rt.components D))
    (v : ↥J.1) (v' : ↥J'.1) :
    U → (K : ↥(rt.components D)) → (↥K.1 → U) → ℝ :=
  fun a =>
    Function.update
      (Function.update (fun (K : ↥(rt.components D)) (_ : ↥K.1 → U) => (1 : ℝ))
        J (fun zJ : ↥J.1 → U => if zJ v = a then 1 else 0))
      J' (fun zJ' : ↥J'.1 → U => if zJ' v' = a then 1 else 0)

lemma collisionTest_apply_J {D : Finset V} {J J' : ↥(rt.components D)}
    {v : ↥J.1} {v' : ↥J'.1} (hJne : J ≠ J') (a : U) :
    rt.collisionTest D J J' v v' a J =
      (fun zJ : ↥J.1 → U => if zJ v = a then 1 else 0) := by
  classical
  simp [collisionTest, Function.update, hJne]

lemma collisionTest_apply_J' {D : Finset V} {J J' : ↥(rt.components D)}
    {v : ↥J.1} {v' : ↥J'.1} (a : U) :
    rt.collisionTest D J J' v v' a J' =
      (fun zJ' : ↥J'.1 → U => if zJ' v' = a then 1 else 0) := by
  classical
  simp [collisionTest, Function.update]

lemma collisionTest_apply_other {D : Finset V} {J J' K : ↥(rt.components D)}
    {v : ↥J.1} {v' : ↥J'.1} (hKJ : K ≠ J) (hKJ' : K ≠ J') (a : U) :
    rt.collisionTest D J J' v v' a K = (fun _ : ↥K.1 → U => (1 : ℝ)) := by
  classical
  simp [collisionTest, Function.update, hKJ, hKJ']

noncomputable def oneTest (D : Finset V) (J : ↥(rt.components D))
    (v : ↥J.1) (a : U) :
    (K : ↥(rt.components D)) → (↥K.1 → U) → ℝ :=
  Function.update (fun (K : ↥(rt.components D)) (_ : ↥K.1 → U) => (1 : ℝ))
    J (fun zJ : ↥J.1 → U => if zJ v = a then 1 else 0)

lemma oneTest_apply_J {D : Finset V} {J : ↥(rt.components D)}
    {v : ↥J.1} (a : U) :
    rt.oneTest D J v a J = (fun zJ : ↥J.1 → U => if zJ v = a then 1 else 0) := by
  classical
  simp [oneTest, Function.update]

lemma oneTest_apply_other {D : Finset V} {J K : ↥(rt.components D)}
    {v : ↥J.1} (hKJ : K ≠ J) (a : U) :
    rt.oneTest D J v a K = (fun _ : ↥K.1 → U => (1 : ℝ)) := by
  classical
  simp [oneTest, Function.update, hKJ]

lemma acceptanceProduct_mul_collisionTest (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {J J' : ↥(rt.components D)} (hJne : J ≠ J')
    {v : ↥J.1} {v' : ↥J'.1} (a : U) (ω : rt.Sample U) :
    (∏ K : ↥(rt.components D),
      rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
        rt.collisionTest D J J' v v' a K
          ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
      rt.acceptanceProduct B hpos D hDI K h l ω *
        (if rt.localX J.2 ω v = a then 1 else 0) *
        (if rt.localX J'.2 ω v' = a then 1 else 0) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  rw [Finset.prod_mul_distrib]
  have hprodF : (∏ K : ↥(rt.components D),
        rt.collisionTest D J J' v v' a K ((e ω.1).2 K)) =
      (if (e ω.1).2 J v = a then 1 else 0) *
        (if (e ω.1).2 J' v' = a then 1 else 0) := by
    rw [prod_eq_mul_mul_of_eq_one_except_two (a := J) (b := J')
      (fun K : ↥(rt.components D) =>
        rt.collisionTest D J J' v v' a K ((e ω.1).2 K)) hJne]
    · rw [rt.collisionTest_apply_J hJne a, rt.collisionTest_apply_J' a]
    · intro K hKJ hKJ'
      rw [rt.collisionTest_apply_other hKJ hKJ' a]
  have hXJ : (e ω.1).2 J v = rt.localX J.2 ω v := by
    rw [rt.innerFunEquiv_snd]
    rfl
  have hXJ' : (e ω.1).2 J' v' = rt.localX J'.2 ω v' := by
    rw [rt.innerFunEquiv_snd]
    rfl
  rw [hprodF, hXJ, hXJ']
  have hAcc : (∏ x : ↥(rt.components D),
      rt.localTest h D hDI l x ((e ω.1).2 x)) =
      rt.acceptanceProduct B hpos D hDI K h l ω := rfl
  rw [hAcc]
  ring

lemma genNum_collisionTest_eq_acceptedMass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {J J' : ↥(rt.components D)} (hJne : J ≠ J')
    {v : ↥J.1} {v' : ↥J'.1} (a : U) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
            rt.collisionTest D J J' v v' a K
              ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.pairAtomEvent D hDI l J J' v v' a) := by
  classical
  unfold acceptedMass
  rw [show rt.pairAtomEvent D hDI l J J' v v' a =
      (rt.phaseFiber D hDI l).filter (fun ω =>
        rt.localX J.2 ω v = a ∧ rt.localX J'.2 ω v' = a) from rfl]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [rt.acceptanceProduct_mul_collisionTest B hpos D hDI K h l hJne a ω]
  by_cases h1 : rt.localX J.2 ω v = a <;>
    by_cases h2 : rt.localX J'.2 ω v' = a <;>
    simp [h1, h2]

lemma acceptanceProduct_mul_oneTest (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {J : ↥(rt.components D)} {v : ↥J.1} (a : U) (ω : rt.Sample U) :
    (∏ K : ↥(rt.components D),
      rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
        rt.oneTest D J v a K
          ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
      rt.acceptanceProduct B hpos D hDI K h l ω *
        (if rt.localX J.2 ω v = a then 1 else 0) := by
  classical
  let e : (↥rt.I → U) ≃
      ((↥D → U) × ((J' : ↥(rt.components D)) → (↥J'.1 → U))) :=
    rt.innerFunEquiv (U := U) D hDI
  rw [Finset.prod_mul_distrib]
  have hprodF : (∏ K : ↥(rt.components D),
        rt.oneTest D J v a K ((e ω.1).2 K)) =
      (if (e ω.1).2 J v = a then 1 else 0) := by
    rw [Fintype.prod_eq_single J]
    · rw [rt.oneTest_apply_J a]
    · intro K hK
      rw [rt.oneTest_apply_other hK a]
  have hXJ : (e ω.1).2 J v = rt.localX J.2 ω v := by
    rw [rt.innerFunEquiv_snd]
    rfl
  rw [hprodF, hXJ]
  have hAcc : (∏ x : ↥(rt.components D),
      rt.localTest h D hDI l x ((e ω.1).2 x)) =
      rt.acceptanceProduct B hpos D hDI K h l ω := rfl
  rw [hAcc]

lemma genNum_oneTest_eq_acceptedMass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {J : ↥(rt.components D)} {v : ↥J.1} (a : U) :
    (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω *
        ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
            rt.oneTest D J v a K
              ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
      rt.acceptedMass B hpos hE D hDI K h l
        (rt.oneAtomEvent D hDI l J v a) := by
  classical
  unfold acceptedMass
  rw [show rt.oneAtomEvent D hDI l J v a =
      (rt.phaseFiber D hDI l).filter (fun ω => rt.localX J.2 ω v = a) from rfl]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [rt.acceptanceProduct_mul_oneTest B hpos D hDI K h l a ω]
  by_cases h1 : rt.localX J.2 ω v = a
  · simp [h1]
  · simp [h1]

lemma phaseFiber_collision_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (J J' : ↥(rt.components D)) (hJne : J ≠ J')
    (v : ↥J.1) (v' : ↥J'.1)
    (F : U → (K : ↥(rt.components D)) → (↥K.1 → U) → ℝ)
    (hFJ : ∀ a : U, F a J = fun zJ => if zJ v = a then 1 else 0)
    (hFJ' : ∀ a : U, F a J' = fun zJ' => if zJ' v' = a then 1 else 0)
    (hFother : ∀ (a : U) (K : ↥(rt.components D)),
      K ≠ J → K ≠ J' → F a K = fun _ => 1)
    (hAtomJ : ∀ a : U,
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J) :
    (∑ a : U,
      ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
              F a K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) /
        ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))))
    ≤ δ / τ := by
  classical
  let T : (J : ↥(rt.components D)) → ℝ := fun J =>
    ∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ
  let atomJ : U → ℝ := fun a => rt.localAtom B hpos D hDI K h l J v a
  let atomJ' : U → ℝ := fun a => rt.localAtom B hpos D hDI K h l J' v' a
  have hTne : ∀ J : ↥(rt.components D), T J ≠ 0 := fun J => ne_of_gt (hTpos J)
  have hZ : ∀ J : ↥(rt.components D),
      (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) ≠ 0 := by
    intro J hJ0
    have hsum0 : (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ) = 0 := hJ0
    have hLzero : ∀ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ = 0 := by
      intro zJ
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun zJ _ => rt.localPhaseWeight_nonneg B hpos D hDI K l J zJ)).mp hsum0
        zJ (Finset.mem_univ zJ)
    have hT0 : T J = 0 := by
      simp only [T]
      apply Finset.sum_eq_zero
      intro zJ _
      rw [hLzero zJ, zero_mul]
    exact (hTne J) hT0
  have hRatio : ∀ a : U,
      ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
              F a K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) /
        ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) =
      atomJ a / T J * (atomJ' a / T J') := by
    intro a
    have hratio := rt.phaseFiber_accepted_ratio B hpos hE D hDI K h l (F a) hF hZ hTne
    rw [hratio]
    have hOther : ∀ Jc : ↥(rt.components D), Jc ≠ J → Jc ≠ J' →
        (∑ zJc : ↥Jc.1 → U,
          rt.localPhaseWeight B hpos D hDI K l Jc zJc *
            rt.localTest h D hDI l Jc zJc * F a Jc zJc) / T Jc = 1 := by
      intro Jc hJcJ hJcJ'
      have hFJc : F a Jc = fun _ => 1 := hFother a Jc hJcJ hJcJ'
      have hsum : (∑ zJc : ↥Jc.1 → U,
          rt.localPhaseWeight B hpos D hDI K l Jc zJc *
            rt.localTest h D hDI l Jc zJc * F a Jc zJc) = T Jc := by
        simp only [T, hFJc]
        apply Finset.sum_congr rfl
        intro zJc _
        rw [mul_one]
      rw [hsum]
      exact div_self (hTne Jc)
    have hJ : (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ *
          rt.localTest h D hDI l J zJ * F a J zJ) / T J =
        atomJ a / T J := by
      congr 1
      simp only [atomJ, localAtom, hFJ a]
      apply Finset.sum_congr rfl
      intro zJ _
      ring
    have hJ' : (∑ zJ' : ↥J'.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J' zJ' *
          rt.localTest h D hDI l J' zJ' * F a J' zJ') / T J' =
        atomJ' a / T J' := by
      congr 1
      simp only [atomJ', localAtom, hFJ' a]
      apply Finset.sum_congr rfl
      intro zJ' _
      ring
    rw [prod_eq_mul_mul_of_eq_one_except_two (a := J) (b := J')
      (fun Jc : ↥(rt.components D) =>
        (∑ zJc : ↥Jc.1 → U,
          rt.localPhaseWeight B hpos D hDI K l Jc zJc *
            rt.localTest h D hDI l Jc zJc * F a Jc zJc) / T Jc) hJne hOther]
    rw [hJ, hJ']
  calc
    (∑ a : U,
      ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
              F a K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) /
        ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))))
        = ∑ a : U, atomJ a / T J * (atomJ' a / T J') := by
          apply Finset.sum_congr rfl
          intro a _
          exact hRatio a
    _ = (1 / (T J * T J')) * ∑ a : U, atomJ a * atomJ' a := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          field_simp [hTne J, hTne J']
    _ ≤ (1 / (T J * T J')) * ((δ / τ) * T J * T J') := by
          apply mul_le_mul_of_nonneg_left
          · have hcol := rt.localCollision_le B hpos D hDI K h hsupp l J J' v v' δ τ hAtomJ
            change (∑ a : U,
              rt.localAtom B hpos D hDI K h l J v a *
                rt.localAtom B hpos D hDI K h l J' v' a) ≤
              (δ / τ) * rt.localTotal B hpos D hDI K h l J *
                rt.localTotal B hpos D hDI K h l J'
            exact hcol
          · have hprodpos : 0 < T J * T J' := mul_pos (hTpos J) (hTpos J')
            exact div_nonneg (by norm_num) (le_of_lt hprodpos)
    _ = δ / τ := by
          have hprodpos : 0 < T J * T J' := mul_pos (hTpos J) (hTpos J')
          field_simp [hTne J, hTne J']

lemma phaseFiber_pairEvent_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (J J' : ↥(rt.components D)) (hJne : J ≠ J')
    (v : ↥J.1) (v' : ↥J'.1)
    (hAtomJ : ∀ a : U,
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.pairEvent D hDI l J J' v v') /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤ δ / τ := by
  classical
  have hbound := rt.phaseFiber_collision_prob_le B hpos hE D hDI K h hsupp δ τ l hF hTpos
    J J' hJne v v' (fun a => rt.collisionTest D J J' v v' a)
    (fun a => rt.collisionTest_apply_J hJne a)
    (fun a => rt.collisionTest_apply_J' a)
    (fun a K hKJ hKJ' => rt.collisionTest_apply_other hKJ hKJ' a)
    hAtomJ
  have hterm : ∀ a : U,
      ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
              rt.collisionTest D J J' v v' a K
                ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) /
        ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
          (fun ω => ∏ K : ↥(rt.components D),
            rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) =
      rt.acceptedMass B hpos hE D hDI K h l (rt.pairAtomEvent D hDI l J J' v v' a) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro a
    have hnum : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
            rt.collisionTest D J J' v v' a K
              ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
        rt.acceptedMass B hpos hE D hDI K h l (rt.pairAtomEvent D hDI l J J' v v' a) /
          (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
      rw [FinProb.condExpect,
        rt.genNum_collisionTest_eq_acceptedMass B hpos hE D hDI K h l hJne a]
    have hden : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) /
          (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
      rw [FinProb.condExpect]
      unfold acceptedMass acceptanceProduct
      rfl
    rw [hnum, hden]
    field_simp [ne_of_gt hF]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)] at hbound
  rw [← Finset.sum_div] at hbound
  rw [← rt.acceptedMass_pairEvent_eq_sum B hpos hE D hDI K h l J J' v v'] at hbound
  exact hbound

lemma phaseFiber_oneAtom_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U)
    (hAtomJ : rt.localAtom B hpos D hDI K h l J v a ≤
      (δ / τ) * rt.localTotal B hpos D hDI K h l J) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.oneAtomEvent D hDI l J v a) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤ δ / τ := by
  classical
  let T : (J : ↥(rt.components D)) → ℝ := fun J =>
    ∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ
  have hTne : ∀ J : ↥(rt.components D), T J ≠ 0 := fun J => ne_of_gt (hTpos J)
  have hZ : ∀ J : ↥(rt.components D),
      (∑ zJ : ↥J.1 → U, rt.localPhaseWeight B hpos D hDI K l J zJ) ≠ 0 :=
    fun J => rt.localZ_ne_zero_of_total_pos B hpos D hDI K h l J (hTpos J)
  have hratio := rt.phaseFiber_accepted_ratio B hpos hE D hDI K h l
    (rt.oneTest D J v a) hF hZ hTne
  have hOther : ∀ Jc : ↥(rt.components D), Jc ≠ J →
      (∑ zJc : ↥Jc.1 → U,
        rt.localPhaseWeight B hpos D hDI K l Jc zJc * rt.localTest h D hDI l Jc zJc *
          rt.oneTest D J v a Jc zJc) / T Jc = 1 := by
    intro Jc hJcJ
    have hFJc : rt.oneTest D J v a Jc = fun _ => 1 := rt.oneTest_apply_other hJcJ a
    have hsum : (∑ zJc : ↥Jc.1 → U,
        rt.localPhaseWeight B hpos D hDI K l Jc zJc * rt.localTest h D hDI l Jc zJc *
          rt.oneTest D J v a Jc zJc) = T Jc := by
      simp only [T, hFJc]
      apply Finset.sum_congr rfl
      intro zJc _
      rw [mul_one]
    rw [hsum]
    exact div_self (hTne Jc)
  have hJ : (∑ zJ : ↥J.1 → U,
      rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ *
        rt.oneTest D J v a J zJ) / T J =
      rt.localAtom B hpos D hDI K h l J v a / T J := by
    congr 1
    rw [rt.oneTest_apply_J a]
    unfold localAtom
    apply Finset.sum_congr rfl
    intro zJ _
    ring
  rw [Fintype.prod_eq_single (f := fun Jc : ↥(rt.components D) =>
    (∑ zJc : ↥Jc.1 → U,
      rt.localPhaseWeight B hpos D hDI K l Jc zJc * rt.localTest h D hDI l Jc zJc *
        rt.oneTest D J v a Jc zJc) / T Jc) J (fun Jc hJc => hOther Jc hJc), hJ] at hratio
  have hbound : rt.localAtom B hpos D hDI K h l J v a / T J ≤ δ / τ := by
    have hTposJ : 0 < T J := hTpos J
    have hatom : rt.localAtom B hpos D hDI K h l J v a ≤ (δ / τ) * T J := by
      change rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J
      exact hAtomJ
    exact (div_le_iff₀ hTposJ).mpr hatom
  have hconv : ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
            rt.oneTest D J v a K
              ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) /
      ((rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K))) =
      rt.acceptedMass B hpos hE D hDI K h l (rt.oneAtomEvent D hDI l J v a) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    have hnum : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K) *
            rt.oneTest D J v a K
              ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
        rt.acceptedMass B hpos hE D hDI K h l (rt.oneAtomEvent D hDI l J v a) /
          (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
      rw [FinProb.condExpect,
        rt.genNum_oneTest_eq_acceptedMass B hpos hE D hDI K h l a]
    have hden : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => ∏ K : ↥(rt.components D),
          rt.localTest h D hDI l K ((rt.innerFunEquiv (U := U) D hDI ω.1).2 K)) =
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) /
          (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l) := by
      rw [FinProb.condExpect]
      unfold acceptedMass acceptanceProduct
      rfl
    rw [hnum, hden]
    field_simp [ne_of_gt hF]
  rw [hconv] at hratio
  rw [hratio]
  exact hbound

abbrev PairIndex (D : Finset V) : Type _ :=
  Σ J : ↥(rt.components D), Σ J' : ↥(rt.components D), (↥J.1 × ↥J'.1)

noncomputable def pairEventOfIndex (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (p : rt.PairIndex D) :
    Finset (rt.Sample U) :=
  rt.pairEvent D hDI l p.1 p.2.1 p.2.2.1 p.2.2.2

noncomputable def oldCollisionEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.PairIndex D)).biUnion
    (fun p => if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅)

lemma oldCollision_acceptMass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (hAtom : ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l))
    (hδτ_nonneg : 0 ≤ δ / τ) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.oldCollisionEvent D hDI l) ≤
      (Fintype.card (rt.PairIndex D) : ℝ) * (δ / τ) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hunion := weighted_biUnion_le w hw
    (Finset.univ : Finset (rt.PairIndex D))
    (fun p => if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅)
  have hLHS : rt.acceptedMass B hpos hE D hDI K h l (rt.oldCollisionEvent D hDI l) =
      ∑ x ∈ rt.oldCollisionEvent D hDI l, w x := rfl
  rw [hLHS]
  have hterm : ∀ p : rt.PairIndex D,
      (∑ x ∈ (if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅), w x) ≤
      (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro p
    by_cases hp : p.1 ≠ p.2.1
    · rw [if_pos hp]
      have hpair := rt.phaseFiber_pairEvent_prob_le B hpos hE D hDI K h hsupp δ τ l hF hTpos
        p.1 p.2.1 hp p.2.2.1 p.2.2.2 (hAtom p.1 p.2.2.1)
      have hm := (div_le_iff₀ hAcc).mp hpair
      change rt.acceptedMass B hpos hE D hDI K h l
          (rt.pairEvent D hDI l p.1 p.2.1 p.2.2.1 p.2.2.2) ≤
        (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
      exact hm
    · rw [if_neg hp]
      simp only [Finset.sum_empty]
      exact mul_nonneg hδτ_nonneg (le_of_lt hAcc)
  have hsum : (∑ p : rt.PairIndex D,
      (∑ x ∈ (if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅), w x)) ≤
      ∑ p : rt.PairIndex D,
        (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    apply Finset.sum_le_sum
    intro p _
    exact hterm p
  have hcard : (∑ p : rt.PairIndex D,
      (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) =
      (Fintype.card (rt.PairIndex D) : ℝ) * (δ / τ) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc
    ∑ x ∈ rt.oldCollisionEvent D hDI l, w x
        ≤ ∑ p : rt.PairIndex D,
            (∑ x ∈ (if p.1 ≠ p.2.1 then rt.pairEventOfIndex D hDI l p else ∅), w x) := hunion
    _ ≤ ∑ p : rt.PairIndex D,
          (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hsum
    _ = (Fintype.card (rt.PairIndex D) : ℝ) * (δ / τ) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hcard

lemma oldCollision_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (hAtom : ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l))
    (hδτ_nonneg : 0 ≤ δ / τ) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.oldCollisionEvent D hDI l) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤
      (Fintype.card (rt.PairIndex D) : ℝ) * (δ / τ) := by
  exact (div_le_iff₀ hAcc).mpr
    (rt.oldCollision_acceptMass_le B hpos hE D hDI K h hsupp δ τ l hF hTpos hAtom hAcc hδτ_nonneg)

abbrev OldLIndex (D : Finset V) : Type _ :=
  Σ J : ↥(rt.components D), Σ v : ↥J.1, (↥D ⊕ ↥(rt.Rset (rt.I \ D)))

noncomputable def oldLCollisionEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.OldLIndex D)).biUnion
    (fun p => rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2))

lemma oldLCollision_acceptMass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (hAtom : ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.oldLCollisionEvent D hDI l) ≤
      (Fintype.card (rt.OldLIndex D) : ℝ) * (δ / τ) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hunion := weighted_biUnion_le w hw
    (Finset.univ : Finset (rt.OldLIndex D))
    (fun p => rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2))
  have hLHS : rt.acceptedMass B hpos hE D hDI K h l (rt.oldLCollisionEvent D hDI l) =
      ∑ x ∈ rt.oldLCollisionEvent D hDI l, w x := rfl
  rw [hLHS]
  have hterm : ∀ p : rt.OldLIndex D,
      (∑ x ∈ rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2), w x) ≤
      (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro p
    have hsingle := rt.phaseFiber_oneAtom_prob_le B hpos hE D hDI K h δ τ l hF hTpos
      p.1 p.2.1 (l p.2.2) (hAtom p.1 p.2.1 (l p.2.2))
    have hm := (div_le_iff₀ hAcc).mp hsingle
    change rt.acceptedMass B hpos hE D hDI K h l
        (rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2)) ≤
      (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
    exact hm
  have hsum : (∑ p : rt.OldLIndex D,
      (∑ x ∈ rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2), w x)) ≤
      ∑ p : rt.OldLIndex D,
        (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    apply Finset.sum_le_sum
    intro p _
    exact hterm p
  have hcard : (∑ p : rt.OldLIndex D,
      (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) =
      (Fintype.card (rt.OldLIndex D) : ℝ) * (δ / τ) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc
    ∑ x ∈ rt.oldLCollisionEvent D hDI l, w x
        ≤ ∑ p : rt.OldLIndex D,
            (∑ x ∈ rt.oneAtomEvent D hDI l p.1 p.2.1 (l p.2.2), w x) := hunion
    _ ≤ ∑ p : rt.OldLIndex D,
          (δ / τ) * rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hsum
    _ = (Fintype.card (rt.OldLIndex D) : ℝ) * (δ / τ) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hcard

lemma oldLCollision_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (δ τ : ℝ)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hTpos : ∀ J : ↥(rt.components D),
      0 < (∑ zJ : ↥J.1 → U,
        rt.localPhaseWeight B hpos D hDI K l J zJ * rt.localTest h D hDI l J zJ))
    (hAtom : ∀ (J : ↥(rt.components D)) (v : ↥J.1) (a : U),
      rt.localAtom B hpos D hDI K h l J v a ≤
        (δ / τ) * rt.localTotal B hpos D hDI K h l J)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.oldLCollisionEvent D hDI l) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤
      (Fintype.card (rt.OldLIndex D) : ℝ) * (δ / τ) := by
  exact (div_le_iff₀ hAcc).mpr
    (rt.oldLCollision_acceptMass_le B hpos hE D hDI K h hsupp δ τ l hF hTpos hAtom hAcc)

abbrev NewRootLIndex (D : Finset V) : Type _ :=
  Σ r : ↥(rt.Rset D), (↥D ⊕ ↥(rt.Rset (rt.I \ D)))

noncomputable def newRootLCollisionEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.NewRootLIndex D)).biUnion
    (fun p => (rt.phaseFiber D hDI l).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 (l p.2)))

lemma newRootLCollision_acceptMass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.newRootLCollisionEvent D hDI l) ≤
      (Fintype.card (rt.NewRootLIndex D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hunion := weighted_biUnion_le w hw
    (Finset.univ : Finset (rt.NewRootLIndex D))
    (fun p => (rt.phaseFiber D hDI l).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 (l p.2)))
  have hLHS : rt.acceptedMass B hpos hE D hDI K h l
      (rt.newRootLCollisionEvent D hDI l) =
      ∑ x ∈ rt.newRootLCollisionEvent D hDI l, w x := rfl
  rw [hLHS]
  have hterm : ∀ p : rt.NewRootLIndex D,
      (∑ x ∈ (rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 (l p.2)), w x) ≤
        (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro p
    have hsingle := rt.phaseFiber_newRootBlock_prob_le B hpos hE D hDI K h l
      x0 hx0 p.1 (rt.constBlock D p.1 (l p.2)) hNr hn hAcc
    have hm := (div_le_iff₀ hAcc).mp hsingle
    change rt.acceptedMass B hpos hE D hDI K h l
        ((rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 (l p.2))) ≤
      (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
    exact hm
  have hsum : (∑ p : rt.NewRootLIndex D,
      (∑ x ∈ (rt.phaseFiber D hDI l).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 (l p.2)), w x)) ≤
      ∑ p : rt.NewRootLIndex D,
        (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    apply Finset.sum_le_sum
    intro p _
    exact hterm p
  have hcard : (∑ p : rt.NewRootLIndex D,
      (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) =
      (Fintype.card (rt.NewRootLIndex D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc
    ∑ x ∈ rt.newRootLCollisionEvent D hDI l, w x
        ≤ ∑ p : rt.NewRootLIndex D,
            (∑ x ∈ (rt.phaseFiber D hDI l).filter
                (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 (l p.2)), w x) :=
            hunion
    _ ≤ ∑ p : rt.NewRootLIndex D,
          (κ / B.avgDegree) *
            rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hsum
    _ = (Fintype.card (rt.NewRootLIndex D) : ℝ) * (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hcard

lemma newRootLCollision_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.newRootLCollisionEvent D hDI l) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤
      (Fintype.card (rt.NewRootLIndex D) : ℝ) * (κ / B.avgDegree) := by
  exact (div_le_iff₀ hAcc).mpr
    (rt.newRootLCollision_acceptMass_le B hpos hE D hDI K h hsupp l x0 hx0 hNr hn hAcc)

lemma acceptedMass_newRootBlock_and_oneAtom_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    (r : ↥(rt.Rset D))
    (J : ↥(rt.components D)) (v : ↥J.1) (a : U)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    rt.acceptedMass B hpos hE D hDI K h l
        ((rt.oneAtomEvent D hDI l J v a).filter
          (fun ω => rt.rootDBlocks D ω.2 r = rt.constBlock D r a))
      ≤ (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.oneAtomEvent D hDI l J v a) := by
  let P : (↥rt.I → U) → Prop := fun x =>
    rt.restrictX x J.1 (rt.component_subset_I J.2) v = a
  let G : (↥rt.I → U) → ℝ := fun x =>
    rt.acceptanceProductOfInner B hpos D hDI K h l x *
      (if P x then 1 else 0)
  let Q : rt.Sample U → Prop := fun ω =>
    rt.rootDBlocks D ω.2 r = rt.constBlock D r a
  have hlocalX : ∀ ω : rt.Sample U,
      rt.localX J.2 ω v =
        rt.restrictX ω.1 J.1 (rt.component_subset_I J.2) v := fun ω => rfl
  have hgen := rt.phaseFiber_newRootBlock_mass_eq B hpos hE D hDI K l x0 hx0 r
    (rt.constBlock D r a) G
  have hLHS : (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1 *
        (if rt.rootDBlocks D ω.2 r = rt.constBlock D r a then 1 else 0)) =
      rt.acceptedMass B hpos hE D hDI K h l
        ((rt.oneAtomEvent D hDI l J v a).filter
          (fun ω => rt.rootDBlocks D ω.2 r = rt.constBlock D r a)) := by
    unfold acceptedMass
    rw [show rt.oneAtomEvent D hDI l J v a =
        (rt.phaseFiber D hDI l).filter
          (fun ω => rt.localX J.2 ω v = a) from rfl]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    rw [rt.acceptanceProduct_eq_ofInner]
    rw [hlocalX ω]
    by_cases hP : P ω.1
    · by_cases hQ : Q ω
      · simp [G, P, Q, hP, hQ]
      · simp [G, P, Q, hP, hQ]
    · simp [G, P, hP]
  have hRHS : (∑ ω ∈ rt.phaseFiber D hDI l,
      (rt.innerPhaseLaw B hpos hE D K).mass ω * G ω.1) =
      rt.acceptedMass B hpos hE D hDI K h l (rt.oneAtomEvent D hDI l J v a) := by
    unfold acceptedMass
    rw [show rt.oneAtomEvent D hDI l J v a =
        (rt.phaseFiber D hDI l).filter
          (fun ω => rt.localX J.2 ω v = a) from rfl]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    rw [rt.acceptanceProduct_eq_ofInner]
    rw [hlocalX ω]
    by_cases hP : P ω.1
    · simp [G, P, hP]
    · simp [G, P, hP]
  rw [hLHS, hRHS] at hgen
  rw [hgen]
  have hnonneg : 0 ≤ rt.acceptedMass B hpos hE D hDI K h l
      (rt.oneAtomEvent D hDI l J v a) := by
    unfold acceptedMass
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  exact mul_le_mul_of_nonneg_right
    (rt.blockDist_inr_mass_le B hpos D K x0 r hNr hn (rt.constBlock D r a)) hnonneg

lemma acceptedMass_subset_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    {S T : Finset (rt.Sample U)} (hST : S ⊆ T) :
    rt.acceptedMass B hpos hE D hDI K h l S ≤
      rt.acceptedMass B hpos hE D hDI K h l T := by
  unfold acceptedMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact hST
  · intro ω _ _
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)

abbrev NewRootOldIndex (D : Finset V) : Type _ :=
  Σ r : ↥(rt.Rset D), Σ J : ↥(rt.components D), (↥J.1 × U)

noncomputable instance NewRootOldIndex.instFintype (D : Finset V) :
    Fintype (rt.NewRootOldIndex (U := U) D) := by
  classical
  infer_instance

noncomputable def newRootOldCollisionEvent (D : Finset V) (hDI : D ⊆ rt.I)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) : Finset (rt.Sample U) :=
  (Finset.univ : Finset (rt.NewRootOldIndex (U := U) D)).biUnion
    (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2))

lemma newRootOldCollision_acceptMass_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.newRootOldCollisionEvent D hDI l) ≤
      (Fintype.card (rt.NewRootOldIndex (U := U) D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  let w : rt.Sample U → ℝ := fun ω =>
    (rt.innerPhaseLaw B hpos hE D K).mass ω *
      rt.acceptanceProduct B hpos D hDI K h l ω
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    exact mul_nonneg (FinProb.mass_nonneg _ ω)
      (rt.acceptanceProduct_nonneg B hpos D hDI K h hsupp l ω)
  have hunion := weighted_biUnion_le w hw
    (Finset.univ : Finset (rt.NewRootOldIndex (U := U) D))
    (fun p => (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
      (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2))
  have hLHS : rt.acceptedMass B hpos hE D hDI K h l
      (rt.newRootOldCollisionEvent D hDI l) =
      ∑ x ∈ rt.newRootOldCollisionEvent D hDI l, w x := rfl
  rw [hLHS]
  have hterm : ∀ p : rt.NewRootOldIndex (U := U) D,
      (∑ x ∈ (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2), w x) ≤
        (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro p
    have hsingle := rt.acceptedMass_newRootBlock_and_oneAtom_le B hpos hE D hDI K h hsupp
      l x0 hx0 p.1 p.2.1 p.2.2.1 p.2.2.2 hNr hn
    have hmono : rt.acceptedMass B hpos hE D hDI K h l
        (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2) ≤
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
      apply rt.acceptedMass_subset_le B hpos hE D hDI K h hsupp l
      exact Finset.filter_subset _ _
    have hκ_nonneg : 0 ≤ κ / B.avgDegree :=
      div_nonneg (le_of_lt hNr.1) (le_of_lt (B.avgDegree_pos hn hE))
    have hbound := le_trans hsingle (mul_le_mul_of_nonneg_left hmono hκ_nonneg)
    change rt.acceptedMass B hpos hE D hDI K h l
        ((rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2)) ≤
      (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)
    exact hbound
  have hsum : (∑ p : rt.NewRootOldIndex (U := U) D,
      (∑ x ∈ (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
          (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2), w x)) ≤
      ∑ p : rt.NewRootOldIndex (U := U) D,
        (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    apply Finset.sum_le_sum
    intro p _
    exact hterm p
  have hcard : (∑ p : rt.NewRootOldIndex (U := U) D,
      (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) =
      (Fintype.card (rt.NewRootOldIndex (U := U) D) : ℝ) * (κ / B.avgDegree) *
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc
    ∑ x ∈ rt.newRootOldCollisionEvent D hDI l, w x
        ≤ ∑ p : rt.NewRootOldIndex (U := U) D,
            (∑ x ∈ (rt.oneAtomEvent D hDI l p.2.1 p.2.2.1 p.2.2.2).filter
                (fun ω => rt.rootDBlocks D ω.2 p.1 = rt.constBlock D p.1 p.2.2.2), w x) :=
            hunion
    _ ≤ ∑ p : rt.NewRootOldIndex (U := U) D,
          (κ / B.avgDegree) *
            rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hsum
    _ = (Fintype.card (rt.NewRootOldIndex (U := U) D) : ℝ) * (κ / B.avgDegree) *
          rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := hcard

lemma newRootOldCollision_prob_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (x0 : ↥rt.I → U) (hx0 : x0 ∈ rt.innerFiber D hDI l)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hAcc : 0 < rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l)) :
    rt.acceptedMass B hpos hE D hDI K h l (rt.newRootOldCollisionEvent D hDI l) /
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) ≤
      (Fintype.card (rt.NewRootOldIndex (U := U) D) : ℝ) * (κ / B.avgDegree) := by
  exact (div_le_iff₀ hAcc).mpr
    (rt.newRootOldCollision_acceptMass_le B hpos hE D hDI K h hsupp l x0 hx0 hNr hn hAcc)

lemma condExpect_phaseFiber_eq_localEvent (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (g : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hl : l ∈ rt.localCoords D hDI ⟨J, hJ⟩ wJ xB)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB)) :
    (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => g J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) =
      (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => g J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) := by
  classical
  have h1 := rt.condExpect_phaseFiber_eq_localRatio B hpos hE D hDI K g l ⟨J, hJ⟩ hF
  have h2 := rt.phaseMean_eq_localRatio B hpos hE D hDI K g ⟨J, hJ⟩ wJ xB l hl hprob
  change (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => g J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) =
    rt.phaseMean B hpos hE D K g (J := J) hJ wJ xB
  rw [h1, h2]

lemma condExpect_phaseFiber_atom_ratio_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hl : l ∈ rt.localCoords D hDI ⟨J, hJ⟩ wJ xB)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.phaseFiber D hDI l))
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h (J := J) hJ wJ xB)
    (v : ↥J) (a : U) :
    (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) /
      (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
        (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) ≤ δ / τ := by
  classical
  let g := rt.atomTest h J v.1 v.2 a
  have hAtomEq : (fun ω => g J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) =
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) := by
    funext ω
    change rt.atomTest h J v.1 v.2 a J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) =
      h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)
    rw [rt.atomTest_apply_self]
  have hMarkovG := rt.condExpect_phaseFiber_eq_localEvent B hpos hE D hDI K g hJ wJ xB l hl hF hprob
  have hMarkovH := rt.condExpect_phaseFiber_eq_localEvent B hpos hE D hDI K h hJ wJ xB l hl hF hprob
  have hNum : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
        (if rt.localX hJ ω v = a then 1 else 0)) =
      (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0)) := by
    rw [← hAtomEq]
    exact hMarkovG
  have hDen : (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.phaseFiber D hDI l)
      (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) =
      (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω)) := hMarkovH
  rw [hNum, hDen]
  exact rt.phaseAtom_ratio_le B hpos hE D hDI K h δ τ c0 hphase hJ wJ xB hprob hmean v a

end LeafRootedTree

end LeafCondition
