import LeafCondition.OneBoundaryCombine
import LeafCondition.EmbeddingDefs

/-!
# The one-boundary combined copy is a class-preserving copy

Packaging the injectivity, adjacency and colour lemmas for `oneBoundaryPsi`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The disjointness and local-embedding properties of a chosen family of
`U`-interior embeddings for a selected list of group copies. -/
def OneBoundaryChoice {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W) : Prop :=
  (∀ i, rt.IsLocalEmbedding B (xU i) f
      (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0)) ∧
  (∀ i, Function.Injective (xU i)) ∧
  (∀ i, Disjoint (oneBoundaryUimg (xU i)) (rt.oneBoundaryFroot f)) ∧
  (∀ i, Disjoint (oneBoundaryUimg (xU i))
      (rt.oneBoundaryVroot hbound hadm φ)) ∧
  (∀ i j, Disjoint (oneBoundaryUimg (xU i))
      (rt.oneBoundaryVimg hbound hadm sel φ j)) ∧
  (∀ i j, i ≠ j →
      Disjoint (oneBoundaryUimg (xU i)) (oneBoundaryUimg (xU j)))

set_option maxHeartbeats 1000000 in
/-- The combined map is a class-preserving copy of the current tree. -/
lemma oneBoundaryPsi_isCopy {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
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
      Disjoint (oneBoundaryUimg (xU i)) (oneBoundaryUimg (xU j)))
    (hcol_f : ∀ r : ↥(rt.Rset Uset), B.colour (f r) = rt.colour r.1)
    (hcol_xU : ∀ i (v : ↥Uset), B.colour (xU i v) = rt.colour v.1)
    (hφ_col : ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (hloc : ∀ i, rt.IsLocalEmbedding B (xU i) f
      (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) z0))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ) :
    HasClassPreservingCopy rt k B := by
  refine ⟨rt.oneBoundaryPsi hbound hadm hUI k f xU sel φ, ?_, ?_, ?_⟩
  · exact rt.oneBoundaryPsi_injective hbound hadm hUI f xU sel φ hf_inj hxU_inj
      hsel_inj hφ_inj hrootAvoid hVavoid_f hU_f hU_Vroot hU_Vint hU_disj
  · intro x y hxy
    exact rt.oneBoundaryPsi_adj hbound hadm hUI B f xU sel φ yI hyB z0 hloc hφ hxy
  · intro x
    exact rt.oneBoundaryPsi_colour hbound hadm hUI B f xU sel φ hcol_f hcol_xU
      hφ_col x

set_option maxHeartbeats 1000000 in
/-- If `k` selected group copies admit a suitable family of `U`-interior
embeddings, then the current tree has a class-preserving `k`-fold copy. -/
lemma eligible_count_le_of_choice {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (xU : Fin k → (↥Uset → W))
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (hk : 0 < k)
    (hsel_inj : Function.Injective sel)
    (hf_inj : Function.Injective f)
    (hrootAvoid : Disjoint (rt.oneBoundaryVroot hbound hadm φ)
      (rt.oneBoundaryFroot f))
    (hVavoid_f : ∀ j, Disjoint (rt.oneBoundaryVimg hbound hadm sel φ j)
      (rt.oneBoundaryFroot f))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ)
    (hφ_col : ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (hchoice : OneBoundaryChoice rt hbound hadm B f xU sel φ yI hyB z0)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B) :
    False := by
  obtain ⟨hloc, hxU_inj, hU_f, hU_Vroot, hU_Vint, hU_disj⟩ := hchoice
  let i0 : Fin k := ⟨0, hk⟩
  have hcol_f : ∀ r : ↥(rt.Rset Uset), B.colour (f r) = rt.colour r.1 := by
    intro r
    exact (hloc i0).2.2 (Sum.inr (Sum.inl r))
  have hcol_xU : ∀ i (v : ↥Uset), B.colour (xU i v) = rt.colour v.1 := by
    intro i v
    exact (hloc i).2.2 (Sum.inl v)
  exact hnoCopy (rt.oneBoundaryPsi_isCopy hbound hadm hUI B f xU sel φ yI hyB z0
    hf_inj hxU_inj hsel_inj hφ.1 hrootAvoid hVavoid_f hU_f hU_Vroot hU_Vint
    hU_disj hcol_f hcol_xU hφ_col hloc hφ)

end LeafRootedTree

end LeafCondition
