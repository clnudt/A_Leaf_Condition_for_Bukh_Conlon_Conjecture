import LeafCondition.PhaseLaw
import LeafCondition.TreeInjectiveMain
import LeafCondition.Packing
import Mathlib

/-!
# Phase definitions

This file defines the sample space `(X_I,W)`, the phase law, the phase event and
the conditions of Definition 3.1 in the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The law of the random tree homomorphism `X_I` of `T[I]`. -/
noncomputable def innerLaw (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) : FinProb (↥rt.I → U) :=
  treeHomLaw (rt.G.induce (↑rt.I : Set V)) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro x y hxy; exact rt.colour_proper hxy) B hpos hE

/-- The sample space of the phase: images on `I` and root records. -/
abbrev Sample (U : Type*) := (↥rt.I → U) × (↥rt.R → U)

/-- The phase law with inner law `X_I` and root kernels. -/
noncomputable def innerPhaseLaw (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J) :
    FinProb (rt.Sample U) :=
  rt.phaseLaw B hpos D K (rt.innerLaw B hpos hE)

/-- Restriction of `X_I` to a subset of `I`. -/
noncomputable def restrictX (x : ↥rt.I → U) (J : Finset V) (hJ : J ⊆ rt.I) :
    ↥J → U :=
  fun v => x ⟨v.1, hJ v.2⟩

/-- Restriction of a root record to the roots adjacent to `J`. -/
noncomputable def restrictW (w : ↥rt.R → U) (J : Finset V) :
    ↥(rt.Rset J) → U :=
  fun r => w ⟨r.1, rt.Rset_subset_R J r.2⟩

/-- Restriction of `X_I` to the boundary of `J`. -/
noncomputable def restrictB (x : ↥rt.I → U) (J : Finset V) :
    ↥(rt.Bset J) → U :=
  fun b => x ⟨b.1, rt.Bset_subset_I J b.2⟩

lemma components_self : rt.components rt.I = ∅ := by
  classical
  ext J
  simp only [Finset.notMem_empty, iff_false]
  intro hJ
  have hsub : J ⊆ rt.I \ rt.I := rt.component_subset_I_sdiff hJ
  have hJempty : J = ∅ := Finset.subset_empty.mp (by simpa using hsub)
  have hne : J.Nonempty := rt.component_nonempty hJ
  exact hne.ne_empty hJempty

lemma I_mem_components_empty : rt.I ∈ rt.components ∅ := by
  rw [rt.mem_components_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa using hv
  · simpa [LeafRootedTree.I] using rt.I_nonempty
  · exact rt.isTree_induce_I.connected
  · intro v hv hvI u hu
    exact (hvI (by simpa using hv)).elim

lemma Bset_I_eq_empty : rt.Bset rt.I = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have h := (rt.mem_Bset).mp hx
  exact h.2.1 h.1

/-- Extend a root record on `Rset I = R` to the full root set. -/
noncomputable def extendW (w : ↥(rt.Rset rt.I) → U) : ↥rt.R → U :=
  fun r => w ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩

lemma restrictW_extendW (w : ↥(rt.Rset rt.I) → U) :
    rt.restrictW (extendW rt w) rt.I = w := by
  funext r
  apply congrArg w
  exact Subtype.ext rfl

lemma extendW_restrictW (w : ↥rt.R → U) :
    rt.extendW (rt.restrictW w rt.I) = w := by
  funext r
  simp [extendW, LeafRootedTree.restrictW]

/-- The image of a root under the extension of a root record. -/
noncomputable def rootImage (w : ↥(rt.Rset rt.I) → U) (r : rt.Root) : U :=
  rt.extendW w ⟨r.1, r.2⟩

/-- Local image of a component (as a function of the whole sample). -/
noncomputable def localX {D J : Finset V} (hJ : J ∈ rt.components D)
    (ω : rt.Sample U) : ↥J → U :=
  rt.restrictX ω.1 J (rt.component_subset_I hJ)

noncomputable def localW (J : Finset V) (ω : rt.Sample U) :
    ↥(rt.Rset J) → U :=
  rt.restrictW ω.2 J

noncomputable def localB (J : Finset V) (ω : rt.Sample U) :
    ↥(rt.Bset J) → U :=
  rt.restrictB ω.1 J

/-- The event that the local data `W_J` and `X_{B_J}` take fixed values. -/
noncomputable def localEvent {D J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω =>
    rt.localW J ω = wJ ∧ rt.localB J ω = xB)

lemma localX_I (ω : rt.Sample U) :
    rt.localX rt.I_mem_components_empty ω = ω.1 := by
  funext v
  rfl

/-- The retained coordinates `(X_D, W_{I\setminus D})` as a function of the sample. -/
noncomputable def phaseCoords (D : Finset V) (hDI : D ⊆ rt.I)
    (ω : rt.Sample U) :
    ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U
  | Sum.inl d => ω.1 ⟨d.1, hDI d.2⟩
  | Sum.inr r => ω.2 ⟨r.1, rt.Rset_subset_R (rt.I \ D) r.2⟩

/-- The conditional mean of `h_J` given `W_J` and `X_{B_J}`. -/
noncomputable def phaseMean (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    {J : Finset V} (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U) : ℝ :=
  (rt.innerPhaseLaw B hpos hE D K).condExpect
    (rt.localEvent hJ wJ xB)
    (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω))

/-- The event `E` of Definition 3.1. -/
def phaseEventPred (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (τ : ℝ) (ω : rt.Sample U) : Prop :=
  Function.Injective (rt.phaseCoords D hDI ω) ∧
    ∀ (J : Finset V) (hJ : J ∈ rt.components D),
      τ ≤ rt.phaseMean B hpos hE D K h hJ
        (rt.localW J ω) (rt.localB J ω)

noncomputable def phaseEvent (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (τ : ℝ) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω => rt.phaseEventPred B hpos hE D hDI K h τ ω)

/-- The support condition and range of the local weights. -/
def phaseSupport (B : BipartiteHost U) (D : Finset V)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ) : Prop :=
  ∀ (J : Finset V) (hJ : J ∈ rt.components D)
    (xJ : ↥J → U) (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U),
    0 ≤ h J xJ wJ xB ∧ h J xJ wJ xB ≤ 1 ∧
      (0 < h J xJ wJ xB → IsLocalEmbedding B xJ wJ xB)

/-- The conditional atom bound (ii) of Definition 3.1. -/
def phaseAtomBound (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ) (δ : ℝ) : Prop :=
  ∀ (J : Finset V) (hJ : J ∈ rt.components D)
    (wJ : ↥(rt.Rset J) → U) (xB : ↥(rt.Bset J) → U),
    0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.localEvent hJ wJ xB) →
    ∀ (v : ↥J) (a : U),
      (rt.innerPhaseLaw B hpos hE D K).condExpect (rt.localEvent hJ wJ xB)
        (fun ω => h J (rt.localX hJ ω) (rt.localW J ω) (rt.localB J ω) *
          (if rt.localX hJ ω v = a then 1 else 0)) ≤ δ

/-- Definition 3.1: a phase with pending set `D`. -/
def IsPhase (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ) : Prop :=
  0 < τ ∧ 0 < c0 ∧ 0 ≤ δ ∧
    rt.phaseSupport B D h ∧
    rt.phaseAtomBound B hpos hE D K h δ ∧
    c0 ≤ (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.phaseEvent B hpos hE D hDI K h τ)

end LeafRootedTree

end LeafCondition
