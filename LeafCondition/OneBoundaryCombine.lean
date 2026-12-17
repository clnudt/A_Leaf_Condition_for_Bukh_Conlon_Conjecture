import LeafCondition.OneBoundaryGroup
import LeafCondition.OneBoundary

/-!
# Combining a `U`-embedding and a `V`-group into a copy of the current tree

This file defines the candidate copy of the current tree constructed from the
one-boundary `U`-embeddings and a registration group of the smaller tree.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- A root's inner neighbour lies in the set of vertices it is adjacent to. -/
lemma root_adj_inner_mem_of_mem_Rset {Uset : Finset V} {r : rt.Root} {v : rt.Inner}
    (hr : r.1 ∈ rt.Rset Uset) (h : rt.G.Adj r.1 v.1) : v.1 ∈ Uset := by
  classical
  obtain ⟨_, u, huU, h_ur⟩ := rt.mem_Rset.mp hr
  have hdeg : deg rt.G r.1 = 1 := (rt.roots_iff_deg_one r.1).mp r.2
  have hcard : (nbrs rt.G r.1).card = 1 := by simpa [deg] using hdeg
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hu_mem : u ∈ nbrs rt.G r.1 := mem_nbrs.mpr h_ur.symm
  have hv_mem : v.1 ∈ nbrs rt.G r.1 := mem_nbrs.mpr h
  have hu_eq : u = z := by
    have hmem : u ∈ ({z} : Finset V) := by rw [← hz]; exact hu_mem
    exact Finset.mem_singleton.mp hmem
  have hv_eq : v.1 = z := by
    have hmem : v.1 ∈ ({z} : Finset V) := by rw [← hz]; exact hv_mem
    exact Finset.mem_singleton.mp hmem
  rw [hv_eq, ← hu_eq]
  exact huU

/-- A root outside `Rset Uset` belongs to `Rset (I \ Uset)`. -/
lemma mem_Rset_sdiff_of_mem_R_of_not_mem {Uset : Finset V} (hUI : Uset ⊆ rt.I)
    {r : V} (hrR : r ∈ rt.R) (hrnot : r ∉ rt.Rset Uset) :
    r ∈ rt.Rset (rt.I \ Uset) := by
  have hR : r ∈ rt.Rset Uset ∪ rt.Rset (rt.I \ Uset) := by
    rw [← rt.Rset_union]
    have hunion : Uset ∪ (rt.I \ Uset) = rt.I :=
      Finset.union_sdiff_of_subset hUI
    rw [hunion, rt.Rset_I_eq]
    exact hrR
  exact (Finset.mem_union.mp hR).resolve_left hrnot

/-- The unique boundary vertex of `Uset`. -/
lemma eq_boundary_of_mem_Bset {Uset : Finset V} {yI : ↥rt.I}
    (hbound : (rt.Bset Uset).card = 1) (hyB : yI.1 ∈ rt.Bset Uset)
    {x : V} (hx : x ∈ rt.Bset Uset) : x = yI.1 := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hbound
  have hyz : yI.1 = z := by
    have hmem : yI.1 ∈ ({z} : Finset V) := by rw [← hz]; exact hyB
    exact Finset.mem_singleton.mp hmem
  have hxz : x = z := by
    have hmem : x ∈ ({z} : Finset V) := by rw [← hz]; exact hx
    exact Finset.mem_singleton.mp hmem
  rw [hxz, hyz]

/-- The root part of the combined copy. -/
noncomputable def oneBoundaryPsiRoot {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (r : rt.Root) : W := by
  classical
  exact if hrU : r.1 ∈ rt.Rset Uset then f ⟨r.1, hrU⟩
  else
    φ (Sum.inl ((rt.oneBoundaryRootEquiv hbound hadm).symm
      ⟨r.1, by
        have hR : r.1 ∈ rt.Rset Uset ∪ rt.Rset (rt.I \ Uset) := by
          rw [← rt.Rset_union]
          have hunion : Uset ∪ (rt.I \ Uset) = rt.I :=
            Finset.union_sdiff_of_subset hUI
          rw [hunion, rt.Rset_I_eq]
          exact r.2
        exact (Finset.mem_union.mp hR).resolve_left hrU⟩))

/-- The inner part of the combined copy. -/
noncomputable def oneBoundaryPsiInner {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    {k : ℕ}
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin k) (v : rt.Inner) : W := by
  classical
  exact if hvU : v.1 ∈ Uset then xU i ⟨v.1, hvU⟩
  else
    φ (Sum.inr (sel i, (rt.oneBoundaryInnerEquiv hbound hadm).symm
      ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvU⟩⟩))

/-- The candidate class-preserving copy of the current tree. -/
noncomputable def oneBoundaryPsi {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (k : ℕ)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W) :
    rt.BlowupVertex k → W
  | Sum.inl r => rt.oneBoundaryPsiRoot hbound hadm hUI f φ r
  | Sum.inr (i, v) => rt.oneBoundaryPsiInner hbound hadm xU sel φ i v

/-- The image of the current `U`-root record. -/
noncomputable def oneBoundaryFroot {Uset : Finset V}
    (f : ↥(rt.Rset Uset) → W) : Finset W :=
  Finset.univ.image f

/-- The image of the current `U`-interior in one copy. -/
noncomputable def oneBoundaryUimg {Uset : Finset V}
    (xU : ↥Uset → W) : Finset W :=
  Finset.univ.image xU

/-- The root images of a registration group. -/
noncomputable def oneBoundaryVroot {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W) : Finset W :=
  Finset.univ.image (fun r : (rt.oneBoundarySmallTree hbound hadm).Root =>
    φ (Sum.inl r))

/-- The `V`-interior image of one copy of a registration group. -/
noncomputable def oneBoundaryVimg {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin k) : Finset W :=
  Finset.univ.image (fun v : (rt.oneBoundarySmallTree hbound hadm).Inner =>
    φ (Sum.inr (sel i, v)))

/-- The `V`-interior image of a single group copy. -/
noncomputable def oneBoundaryCopyVimg {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin K) : Finset W :=
  Finset.univ.image (fun v : (rt.oneBoundarySmallTree hbound hadm).Inner =>
    φ (Sum.inr (i, v)))

lemma oneBoundaryVimg_eq_copyVimg {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin k) :
    rt.oneBoundaryVimg hbound hadm sel φ i =
      rt.oneBoundaryCopyVimg hbound hadm φ (sel i) := rfl

lemma oneBoundaryPsiRoot_mem_Froot {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (r : rt.Root) (hrU : r.1 ∈ rt.Rset Uset) :
    rt.oneBoundaryPsiRoot hbound hadm hUI f φ r ∈ rt.oneBoundaryFroot f := by
  classical
  unfold oneBoundaryPsiRoot
  rw [dif_pos hrU]
  exact Finset.mem_image.mpr ⟨⟨r.1, hrU⟩, Finset.mem_univ _, rfl⟩

lemma oneBoundaryPsiRoot_mem_Vroot {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (r : rt.Root) (hrU : r.1 ∉ rt.Rset Uset) :
    rt.oneBoundaryPsiRoot hbound hadm hUI f φ r ∈
      rt.oneBoundaryVroot hbound hadm φ := by
  classical
  unfold oneBoundaryPsiRoot
  rw [dif_neg hrU]
  have hR : r.1 ∈ rt.Rset Uset ∪ rt.Rset (rt.I \ Uset) := by
    rw [← rt.Rset_union]
    have hunion : Uset ∪ (rt.I \ Uset) = rt.I :=
      Finset.union_sdiff_of_subset hUI
    rw [hunion, rt.Rset_I_eq]
    exact r.2
  have hrV : r.1 ∈ rt.Rset (rt.I \ Uset) :=
    (Finset.mem_union.mp hR).resolve_left hrU
  let rSt : (rt.oneBoundarySmallTree hbound hadm).Root :=
    (rt.oneBoundaryRootEquiv hbound hadm).symm ⟨r.1, hrV⟩
  refine Finset.mem_image.mpr ⟨rSt, Finset.mem_univ _, ?_⟩
  exact congrArg (fun x : (rt.oneBoundarySmallTree hbound hadm).Root =>
      φ (Sum.inl x)) (Subtype.ext (Subtype.ext rfl))

lemma oneBoundaryPsiInner_mem_Uimg {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin k) (v : rt.Inner) (hvU : v.1 ∈ Uset) :
    rt.oneBoundaryPsiInner hbound hadm xU sel φ i v ∈
      oneBoundaryUimg (xU i) := by
  classical
  unfold oneBoundaryPsiInner
  rw [dif_pos hvU]
  exact Finset.mem_image.mpr ⟨⟨v.1, hvU⟩, Finset.mem_univ _, rfl⟩

lemma oneBoundaryPsiInner_mem_Vimg {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin k) (v : rt.Inner) (hvU : v.1 ∉ Uset) :
    rt.oneBoundaryPsiInner hbound hadm xU sel φ i v ∈
      rt.oneBoundaryVimg hbound hadm sel φ i := by
  classical
  unfold oneBoundaryPsiInner
  rw [dif_neg hvU]
  let vSt : (rt.oneBoundarySmallTree hbound hadm).Inner :=
    (rt.oneBoundaryInnerEquiv hbound hadm).symm
      ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvU⟩⟩
  refine Finset.mem_image.mpr ⟨vSt, Finset.mem_univ _, ?_⟩
  exact congrArg (fun y : (rt.oneBoundarySmallTree hbound hadm).Inner =>
      φ (Sum.inr (sel i, y))) (Subtype.ext (Subtype.ext rfl))

set_option maxHeartbeats 1000000 in
/-- The root part of the combined copy is injective. -/
lemma oneBoundaryPsiRoot_injective {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (hf_inj : Function.Injective f)
    (hφ_inj : Function.Injective φ)
    (hrootAvoid : Disjoint (rt.oneBoundaryVroot hbound hadm φ)
      (rt.oneBoundaryFroot f)) :
    Function.Injective (rt.oneBoundaryPsiRoot hbound hadm hUI f φ) := by
  classical
  intro r1 r2 h
  by_cases h1 : r1.1 ∈ rt.Rset Uset <;> by_cases h2 : r2.1 ∈ rt.Rset Uset
  · have hf : f ⟨r1.1, h1⟩ = f ⟨r2.1, h2⟩ := by
      unfold oneBoundaryPsiRoot at h
      rw [dif_pos h1, dif_pos h2] at h
      exact h
    have heq := hf_inj hf
    exact Subtype.ext (congrArg (fun x : ↥(rt.Rset Uset) => x.1) heq)
  · have hmem1 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 ∈
        rt.oneBoundaryFroot f :=
      rt.oneBoundaryPsiRoot_mem_Froot hbound hadm hUI f φ r1 h1
    have hmem2 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 ∈
        rt.oneBoundaryVroot hbound hadm φ :=
      rt.oneBoundaryPsiRoot_mem_Vroot hbound hadm hUI f φ r2 h2
    exact (Finset.disjoint_left.mp hrootAvoid hmem2 (h ▸ hmem1)).elim
  · have hmem1 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 ∈
        rt.oneBoundaryVroot hbound hadm φ :=
      rt.oneBoundaryPsiRoot_mem_Vroot hbound hadm hUI f φ r1 h1
    have hmem2 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 ∈
        rt.oneBoundaryFroot f :=
      rt.oneBoundaryPsiRoot_mem_Froot hbound hadm hUI f φ r2 h2
    exact (Finset.disjoint_left.mp hrootAvoid hmem1 (h.symm ▸ hmem2)).elim
  · unfold oneBoundaryPsiRoot at h
    rw [dif_neg h1, dif_neg h2] at h
    have hsum := hφ_inj h
    have hrSt := Sum.inl.inj hsum
    have hsub := congrArg (rt.oneBoundaryRootEquiv hbound hadm) hrSt
    exact Subtype.ext (by simpa using congrArg Subtype.val hsub)

set_option maxHeartbeats 1000000 in
/-- The inner part of the combined copy is injective. -/
lemma oneBoundaryPsiInner_injective {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (hxU_inj : ∀ i, Function.Injective (xU i))
    (hsel_inj : Function.Injective sel)
    (hφ_inj : Function.Injective φ)
    (hU_disj : ∀ i j, i ≠ j →
      Disjoint (oneBoundaryUimg (xU i)) (oneBoundaryUimg (xU j)))
    (hU_Vint : ∀ i j, Disjoint (oneBoundaryUimg (xU i))
      (rt.oneBoundaryVimg hbound hadm sel φ j)) :
    Function.Injective (fun p : Fin k × rt.Inner =>
      rt.oneBoundaryPsiInner hbound hadm xU sel φ p.1 p.2) := by
  classical
  intro p1 p2 h
  obtain ⟨i1, v1⟩ := p1
  obtain ⟨i2, v2⟩ := p2
  change rt.oneBoundaryPsiInner hbound hadm xU sel φ i1 v1 =
    rt.oneBoundaryPsiInner hbound hadm xU sel φ i2 v2 at h
  by_cases hv1 : v1.1 ∈ Uset <;> by_cases hv2 : v2.1 ∈ Uset
  · by_cases hij : i1 = i2
    · subst i2
      unfold oneBoundaryPsiInner at h
      rw [dif_pos hv1, dif_pos hv2] at h
      have heq := hxU_inj i1 h
      exact Prod.ext rfl (Subtype.ext
        (congrArg (fun x : ↥Uset => x.1) heq))
    · have hmem1 := rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i1 v1 hv1
      have hmem2 := rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i2 v2 hv2
      exact (Finset.disjoint_left.mp (hU_disj i1 i2 hij) hmem1 (h ▸ hmem2)).elim
  · have hmem1 := rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i1 v1 hv1
    have hmem2 := rt.oneBoundaryPsiInner_mem_Vimg hbound hadm xU sel φ i2 v2 hv2
    exact (Finset.disjoint_left.mp (hU_Vint i1 i2) hmem1 (h ▸ hmem2)).elim
  · have hmem1 := rt.oneBoundaryPsiInner_mem_Vimg hbound hadm xU sel φ i1 v1 hv1
    have hmem2 := rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i2 v2 hv2
    exact (Finset.disjoint_left.mp (hU_Vint i2 i1) hmem2
      (h.symm ▸ hmem1)).elim
  · unfold oneBoundaryPsiInner at h
    rw [dif_neg hv1, dif_neg hv2] at h
    have hsum := hφ_inj h
    have hpair := Sum.inr.inj hsum
    have hsel : sel i1 = sel i2 := (Prod.mk.inj hpair).1
    have hvSt : (rt.oneBoundaryInnerEquiv hbound hadm).symm
          ⟨v1.1, Finset.mem_sdiff.mpr ⟨v1.2, hv1⟩⟩ =
        (rt.oneBoundaryInnerEquiv hbound hadm).symm
          ⟨v2.1, Finset.mem_sdiff.mpr ⟨v2.2, hv2⟩⟩ := (Prod.mk.inj hpair).2
    have hi := hsel_inj hsel
    subst i2
    have hsub := congrArg (rt.oneBoundaryInnerEquiv hbound hadm) hvSt
    have hv : v1.1 = v2.1 := by
      simpa using congrArg (fun x : ↥(rt.I \ Uset) => x.1) hsub
    exact Prod.ext rfl (Subtype.ext hv)

set_option maxHeartbeats 1000000 in
/-- The candidate combined copy is injective. -/
lemma oneBoundaryPsi_injective {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (hf_inj : Function.Injective f)
    (hxU_inj : ∀ i, Function.Injective (xU i))
    (hsel_inj : Function.Injective sel)
    (hφ_inj : Function.Injective φ)
    (hrootAvoid : Disjoint (rt.oneBoundaryVroot hbound hadm φ)
      (rt.oneBoundaryFroot f))
    (hVavoid_f : ∀ j, Disjoint (rt.oneBoundaryVimg hbound hadm sel φ j)
      (rt.oneBoundaryFroot f))
    (hU_f : ∀ i, Disjoint (oneBoundaryUimg (xU i)) (rt.oneBoundaryFroot f))
    (hU_Vroot : ∀ i, Disjoint (oneBoundaryUimg (xU i))
      (rt.oneBoundaryVroot hbound hadm φ))
    (hU_Vint : ∀ i j, Disjoint (oneBoundaryUimg (xU i))
      (rt.oneBoundaryVimg hbound hadm sel φ j))
    (hU_disj : ∀ i j, i ≠ j →
      Disjoint (oneBoundaryUimg (xU i)) (oneBoundaryUimg (xU j))) :
    Function.Injective (rt.oneBoundaryPsi hbound hadm hUI k f xU sel φ) := by
  classical
  intro a b h
  rcases a with r1 | ⟨i1, v1⟩ <;> rcases b with r2 | ⟨i2, v2⟩
  · change rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 =
      rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 at h
    exact congrArg Sum.inl
      (rt.oneBoundaryPsiRoot_injective hbound hadm hUI f φ hf_inj hφ_inj
        hrootAvoid h)
  · change rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 =
      rt.oneBoundaryPsiInner hbound hadm xU sel φ i2 v2 at h
    by_cases hr : r1.1 ∈ rt.Rset Uset
    · by_cases hv : v2.1 ∈ Uset
      · have hmem1 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 ∈
            rt.oneBoundaryFroot f :=
          rt.oneBoundaryPsiRoot_mem_Froot hbound hadm hUI f φ r1 hr
        have hmem2 : rt.oneBoundaryPsiInner hbound hadm xU sel φ i2 v2 ∈
            oneBoundaryUimg (xU i2) :=
          rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i2 v2 hv
        exact (Finset.disjoint_left.mp (hU_f i2) hmem2 (h ▸ hmem1)).elim
      · have hmem1 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 ∈
            rt.oneBoundaryFroot f :=
          rt.oneBoundaryPsiRoot_mem_Froot hbound hadm hUI f φ r1 hr
        have hmem2 : rt.oneBoundaryPsiInner hbound hadm xU sel φ i2 v2 ∈
            rt.oneBoundaryVimg hbound hadm sel φ i2 :=
          rt.oneBoundaryPsiInner_mem_Vimg hbound hadm xU sel φ i2 v2 hv
        exact (Finset.disjoint_left.mp (hVavoid_f i2) hmem2 (h ▸ hmem1)).elim
    · by_cases hv : v2.1 ∈ Uset
      · have hmem1 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r1 ∈
            rt.oneBoundaryVroot hbound hadm φ :=
          rt.oneBoundaryPsiRoot_mem_Vroot hbound hadm hUI f φ r1 hr
        have hmem2 : rt.oneBoundaryPsiInner hbound hadm xU sel φ i2 v2 ∈
            oneBoundaryUimg (xU i2) :=
          rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i2 v2 hv
        exact (Finset.disjoint_left.mp (hU_Vroot i2) hmem2 (h ▸ hmem1)).elim
      · unfold oneBoundaryPsiRoot oneBoundaryPsiInner at h
        rw [dif_neg hr, dif_neg hv] at h
        have hsum := hφ_inj h
        nomatch hsum
  · change rt.oneBoundaryPsiInner hbound hadm xU sel φ i1 v1 =
      rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 at h
    by_cases hv : v1.1 ∈ Uset
    · by_cases hr : r2.1 ∈ rt.Rset Uset
      · have hmem1 : rt.oneBoundaryPsiInner hbound hadm xU sel φ i1 v1 ∈
            oneBoundaryUimg (xU i1) :=
          rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i1 v1 hv
        have hmem2 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 ∈
            rt.oneBoundaryFroot f :=
          rt.oneBoundaryPsiRoot_mem_Froot hbound hadm hUI f φ r2 hr
        exact (Finset.disjoint_left.mp (hU_f i1) hmem1 (h.symm ▸ hmem2)).elim
      · have hmem1 : rt.oneBoundaryPsiInner hbound hadm xU sel φ i1 v1 ∈
            oneBoundaryUimg (xU i1) :=
          rt.oneBoundaryPsiInner_mem_Uimg hbound hadm xU sel φ i1 v1 hv
        have hmem2 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 ∈
            rt.oneBoundaryVroot hbound hadm φ :=
          rt.oneBoundaryPsiRoot_mem_Vroot hbound hadm hUI f φ r2 hr
        exact (Finset.disjoint_left.mp (hU_Vroot i1) hmem1
          (h.symm ▸ hmem2)).elim
    · by_cases hr : r2.1 ∈ rt.Rset Uset
      · have hmem1 : rt.oneBoundaryPsiInner hbound hadm xU sel φ i1 v1 ∈
            rt.oneBoundaryVimg hbound hadm sel φ i1 :=
          rt.oneBoundaryPsiInner_mem_Vimg hbound hadm xU sel φ i1 v1 hv
        have hmem2 : rt.oneBoundaryPsiRoot hbound hadm hUI f φ r2 ∈
            rt.oneBoundaryFroot f :=
          rt.oneBoundaryPsiRoot_mem_Froot hbound hadm hUI f φ r2 hr
        exact (Finset.disjoint_left.mp (hVavoid_f i1) hmem1
          (h.symm ▸ hmem2)).elim
      · unfold oneBoundaryPsiRoot oneBoundaryPsiInner at h
        rw [dif_neg hv, dif_neg hr] at h
        have hsum := hφ_inj h
        nomatch hsum
  · change rt.oneBoundaryPsiInner hbound hadm xU sel φ i1 v1 =
      rt.oneBoundaryPsiInner hbound hadm xU sel φ i2 v2 at h
    exact congrArg Sum.inr
      (rt.oneBoundaryPsiInner_injective hbound hadm xU sel φ hxU_inj hsel_inj
        hφ_inj hU_disj hU_Vint h)

/-- The vertex of the big tree underlying a vertex of the smaller blow-up. -/
noncomputable def smallBlowupToBig {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K) : V :=
  match x with
  | Sum.inl r => r.1.1
  | Sum.inr (_, v) => v.1.1

lemma oneBoundarySmallTree_blowupColour {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K) :
    (rt.oneBoundarySmallTree hbound hadm).blowupColour K x =
      rt.colour (rt.smallBlowupToBig hbound hadm x) := by
  cases x with
  | inl r =>
    show (rt.oneBoundarySmallTree hbound hadm).colour r.1 = rt.colour r.1.1
    exact rt.oneBoundarySmallTree_colour hbound hadm r.1
  | inr p =>
    obtain ⟨i, v⟩ := p
    show (rt.oneBoundarySmallTree hbound hadm).colour v.1 = rt.colour v.1.1
    exact rt.oneBoundarySmallTree_colour hbound hadm v.1

lemma oneBoundary_classCopy_colour {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (B : BipartiteHost W) (hbound : (rt.Bset Uset).card = 1)
    (hadm : rt.IsAdmissible lam)
    {φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W}
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ) :
    ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x) := by
  intro x
  rw [hφ.2.2 x]
  exact rt.oneBoundarySmallTree_blowupColour hbound hadm x

set_option maxHeartbeats 1000000 in
/-- The candidate combined copy is colour-preserving. -/
lemma oneBoundaryPsi_colour {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (hcol_f : ∀ r : ↥(rt.Rset Uset), B.colour (f r) = rt.colour r.1)
    (hcol_xU : ∀ i (v : ↥Uset), B.colour (xU i v) = rt.colour v.1)
    (hφ_col : ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x)) :
    ∀ x : rt.BlowupVertex k,
      B.colour (rt.oneBoundaryPsi hbound hadm hUI k f xU sel φ x) =
        rt.blowupColour k x := by
  classical
  intro x
  rcases x with r | ⟨i, v⟩
  · change B.colour (rt.oneBoundaryPsiRoot hbound hadm hUI f φ r) =
      rt.colour r.1
    by_cases hr : r.1 ∈ rt.Rset Uset
    · unfold oneBoundaryPsiRoot
      rw [dif_pos hr]
      exact hcol_f ⟨r.1, hr⟩
    · unfold oneBoundaryPsiRoot
      rw [dif_neg hr]
      rw [hφ_col]
      simp [smallBlowupToBig, oneBoundaryRootEquiv_symm_apply]
  · change B.colour (rt.oneBoundaryPsiInner hbound hadm xU sel φ i v) =
      rt.colour v.1
    by_cases hv : v.1 ∈ Uset
    · unfold oneBoundaryPsiInner
      rw [dif_pos hv]
      exact hcol_xU i ⟨v.1, hv⟩
    · unfold oneBoundaryPsiInner
      rw [dif_neg hv]
      rw [hφ_col]
      simp [smallBlowupToBig, oneBoundaryInnerEquiv_symm_apply]

set_option maxHeartbeats 1000000 in
/-- A root-to-inner adjacency is preserved by the combined copy. -/
lemma oneBoundaryPsiRootInner_adj {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (hloc : ∀ i, rt.IsLocalEmbedding B (xU i) f
      (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ) :
    ∀ (r : rt.Root) (j : Fin k) (w : rt.Inner),
      rt.G.Adj r.1 w.1 →
      B.G.Adj (rt.oneBoundaryPsiRoot hbound hadm hUI f φ r)
        (rt.oneBoundaryPsiInner hbound hadm xU sel φ j w) := by
  classical
  intro r j w hadj
  by_cases hr : r.1 ∈ rt.Rset Uset
  · have hwU : w.1 ∈ Uset := rt.root_adj_inner_mem_of_mem_Rset hr hadj
    unfold oneBoundaryPsiRoot oneBoundaryPsiInner
    rw [dif_pos hr, dif_pos hwU]
    exact (hloc j).2.1 (u := Sum.inr (Sum.inl ⟨r.1, hr⟩))
      (v := Sum.inl ⟨w.1, hwU⟩) hadj
  · have hrV : r.1 ∈ rt.Rset (rt.I \ Uset) :=
      rt.mem_Rset_sdiff_of_mem_R_of_not_mem hUI r.2 hr
    have hwV : w.1 ∈ rt.I \ Uset :=
      rt.root_adj_inner_mem_of_mem_Rset (Uset := rt.I \ Uset) hrV hadj
    have hwNotU : w.1 ∉ Uset := (Finset.mem_sdiff.mp hwV).2
    unfold oneBoundaryPsiRoot oneBoundaryPsiInner
    rw [dif_neg hr, dif_neg hwNotU]
    apply hφ.2.1
    change rt.G.Adj
      ((rt.oneBoundaryRootEquiv hbound hadm).symm ⟨r.1, hrV⟩).1.1
      ((rt.oneBoundaryInnerEquiv hbound hadm).symm ⟨w.1, hwV⟩).1.1
    rw [rt.oneBoundaryRootEquiv_symm_apply hbound hadm ⟨r.1, hrV⟩,
      rt.oneBoundaryInnerEquiv_symm_apply hbound hadm ⟨w.1, hwV⟩]
    exact hadj

set_option maxHeartbeats 1000000 in
/-- An inner-to-inner adjacency is preserved by the combined copy. -/
lemma oneBoundaryPsiInnerInner_adj {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (hloc : ∀ i, rt.IsLocalEmbedding B (xU i) f
      (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ) :
    ∀ (i : Fin k) (v w : rt.Inner),
      rt.G.Adj v.1 w.1 →
      B.G.Adj (rt.oneBoundaryPsiInner hbound hadm xU sel φ i v)
        (rt.oneBoundaryPsiInner hbound hadm xU sel φ i w) := by
  classical
  intro i v w hadj
  by_cases hv : v.1 ∈ Uset <;> by_cases hw : w.1 ∈ Uset
  · unfold oneBoundaryPsiInner
    rw [dif_pos hv, dif_pos hw]
    exact (hloc i).2.1 (u := Sum.inl ⟨v.1, hv⟩)
      (v := Sum.inl ⟨w.1, hw⟩) hadj
  · have hwB : w.1 ∈ rt.Bset Uset :=
      rt.mem_Bset.mpr ⟨w.2, hw, v.1, hv, hadj⟩
    have hwY : w.1 = yI.1 := rt.eq_boundary_of_mem_Bset hbound hyB hwB
    let wSt : (rt.oneBoundarySmallTree hbound hadm).Inner :=
      (rt.oneBoundaryInnerEquiv hbound hadm).symm
        ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩
    have hwSt : wSt = rt.oneBoundaryInner hbound hadm := by
      apply Subtype.ext
      apply Subtype.ext
      rw [rt.oneBoundaryInnerEquiv_symm_apply hbound hadm
        ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩]
      have hyY : (rt.oneBoundaryInner hbound hadm).1.1 = yI.1 :=
        rt.eq_boundary_of_mem_Bset hbound hyB
          (rt.oneBoundaryInner_mem_Bset hbound hadm)
      rw [hwY, hyY]
    unfold oneBoundaryPsiInner
    rw [dif_pos hv, dif_neg hw]
    change B.G.Adj (xU i ⟨v.1, hv⟩) (φ (Sum.inr (sel i, wSt)))
    rw [hwSt]
    have hb : (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
        ⟨yI.1, hyB⟩ = φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm)) :=
      rt.boundaryRecord_apply_eq Uset yI _ z0 ⟨yI.1, hyB⟩ rfl
    have hmain := (hloc i).2.1
      (u := Sum.inl ⟨v.1, hv⟩)
      (v := Sum.inr (Sum.inr ⟨yI.1, hyB⟩)) (by
        change rt.G.Adj v.1 yI.1
        simpa [hwY] using hadj)
    have hfun1 : rt.localFun (xU i) f (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
        (Sum.inl ⟨v.1, hv⟩) = xU i ⟨v.1, hv⟩ := rfl
    have hfun2 : rt.localFun (xU i) f (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
        (Sum.inr (Sum.inr ⟨yI.1, hyB⟩)) =
        (rt.boundaryRecord Uset yI
          (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
          ⟨yI.1, hyB⟩ := rfl
    rw [hfun1, hfun2, hb] at hmain
    exact hmain
  · have hvB : v.1 ∈ rt.Bset Uset :=
      rt.mem_Bset.mpr ⟨v.2, hv, w.1, hw, hadj.symm⟩
    have hvY : v.1 = yI.1 := rt.eq_boundary_of_mem_Bset hbound hyB hvB
    let vSt : (rt.oneBoundarySmallTree hbound hadm).Inner :=
      (rt.oneBoundaryInnerEquiv hbound hadm).symm
        ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
    have hvSt : vSt = rt.oneBoundaryInner hbound hadm := by
      apply Subtype.ext
      apply Subtype.ext
      rw [rt.oneBoundaryInnerEquiv_symm_apply hbound hadm
        ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩]
      have hyY : (rt.oneBoundaryInner hbound hadm).1.1 = yI.1 :=
        rt.eq_boundary_of_mem_Bset hbound hyB
          (rt.oneBoundaryInner_mem_Bset hbound hadm)
      rw [hvY, hyY]
    unfold oneBoundaryPsiInner
    rw [dif_neg hv, dif_pos hw]
    change B.G.Adj (φ (Sum.inr (sel i, vSt))) (xU i ⟨w.1, hw⟩)
    rw [hvSt]
    have hb : (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
        ⟨yI.1, hyB⟩ = φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm)) :=
      rt.boundaryRecord_apply_eq Uset yI _ z0 ⟨yI.1, hyB⟩ rfl
    have hmain := (hloc i).2.1
      (u := Sum.inr (Sum.inr ⟨yI.1, hyB⟩))
      (v := Sum.inl ⟨w.1, hw⟩) (by
        change rt.G.Adj yI.1 w.1
        simpa [hvY] using hadj)
    have hfun1 : rt.localFun (xU i) f (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
        (Sum.inr (Sum.inr ⟨yI.1, hyB⟩)) =
        (rt.boundaryRecord Uset yI
          (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
          ⟨yI.1, hyB⟩ := rfl
    have hfun2 : rt.localFun (xU i) f (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)
        (Sum.inl ⟨w.1, hw⟩) = xU i ⟨w.1, hw⟩ := rfl
    rw [hfun1, hfun2, hb] at hmain
    exact hmain
  · unfold oneBoundaryPsiInner
    rw [dif_neg hv, dif_neg hw]
    apply hφ.2.1
    change sel i = sel i ∧ rt.G.Adj
      ((rt.oneBoundaryInnerEquiv hbound hadm).symm
        ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1.1
      ((rt.oneBoundaryInnerEquiv hbound hadm).symm
        ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩).1.1
    refine ⟨rfl, ?_⟩
    rw [rt.oneBoundaryInnerEquiv_symm_apply hbound hadm
        ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩,
      rt.oneBoundaryInnerEquiv_symm_apply hbound hadm
        ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hw⟩⟩]
    exact hadj

set_option maxHeartbeats 1000000 in
/-- The candidate combined copy preserves adjacency. -/
lemma oneBoundaryPsi_adj {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (hloc : ∀ i, rt.IsLocalEmbedding B (xU i) f
      (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ) :
    ∀ {x y : rt.BlowupVertex k}, (rt.blowup k).Adj x y →
      B.G.Adj (rt.oneBoundaryPsi hbound hadm hUI k f xU sel φ x)
        (rt.oneBoundaryPsi hbound hadm hUI k f xU sel φ y) := by
  classical
  intro x y hxy
  rcases x with r | ⟨i, v⟩ <;> rcases y with r' | ⟨j, w⟩
  · exact hxy.elim
  · change rt.G.Adj r.1 w.1 at hxy
    exact rt.oneBoundaryPsiRootInner_adj hbound hadm hUI B f xU sel φ yI hyB
      z0 hloc hφ r j w hxy
  · change rt.G.Adj v.1 r'.1 at hxy
    exact (rt.oneBoundaryPsiRootInner_adj hbound hadm hUI B f xU sel φ yI hyB
      z0 hloc hφ r' i v hxy.symm).symm
  · change i = j ∧ rt.G.Adj v.1 w.1 at hxy
    obtain ⟨hij, hadj⟩ := hxy
    subst j
    exact rt.oneBoundaryPsiInnerInner_adj hbound hadm hUI B f xU sel φ yI hyB
      z0 hloc hφ i v w hadj

end LeafRootedTree

end LeafCondition
