import LeafCondition.PhaseDefs
import LeafCondition.TerminalPhase
import Mathlib

/-!
# Acceptance weights for phases

The acceptance weight of a phase is the product of the local weights of all
old components.  We use the weighted (integrated-coin) convention: the
accepted mass of a set of samples is the expected acceptance probability,
which avoids introducing auxiliary coin variables.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hih := ih hs0 hs1
      have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
      have hmul : f a * (∏ i ∈ s, f i) ≤ 1 * 1 :=
        mul_le_mul ha1 hih hprod0 (by norm_num)
      simpa using hmul

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The acceptance weight of a sample, the product of the local weights of
all old components. -/
noncomputable def acceptWeight (D : Finset V)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) → (↥(rt.Bset J) → U) → ℝ)
    (ω : rt.Sample U) : ℝ :=
  ∏ J : ↥(rt.components D),
    h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)

lemma acceptWeight_nonneg (B : BipartiteHost U) {D : Finset V}
    {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ}
    (hsupp : rt.phaseSupport B D h) (ω : rt.Sample U) :
    0 ≤ rt.acceptWeight D h ω := by
  classical
  unfold acceptWeight
  apply Finset.prod_nonneg
  intro J _
  exact (hsupp J.1 J.2 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)).1

lemma acceptWeight_le_one (B : BipartiteHost U) {D : Finset V}
    {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ}
    (hsupp : rt.phaseSupport B D h) (ω : rt.Sample U) :
    rt.acceptWeight D h ω ≤ 1 := by
  classical
  unfold acceptWeight
  apply prod_le_one_of_nonneg_le_one (s := Finset.univ)
  · intro J _
    exact (hsupp J.1 J.2 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)).1
  · intro J _
    exact (hsupp J.1 J.2 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω)).2.1

lemma acceptWeight_self {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
    (↥(rt.Bset J) → U) → ℝ} (ω : rt.Sample U) :
    rt.acceptWeight rt.I h ω = 1 := by
  classical
  unfold acceptWeight
  haveI : IsEmpty ↥(rt.components rt.I) :=
    (Finset.isEmpty_coe_sort).mpr rt.components_self
  exact Fintype.prod_empty (fun J : ↥(rt.components rt.I) =>
    h J.1 (rt.localX J.2 ω) (rt.localW J.1 ω) (rt.localB J.1 ω))

/-- The accepted mass of a set of samples (integrated over independent
acceptance coins). -/
noncomputable def acceptMass (p : FinProb (rt.Sample U)) (D : Finset V)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) → (↥(rt.Bset J) → U) → ℝ)
    (S : Finset (rt.Sample U)) : ℝ :=
  ∑ ω ∈ S, p.mass ω * rt.acceptWeight D h ω

lemma acceptMass_nonneg (p : FinProb (rt.Sample U)) (B : BipartiteHost U)
    {D : Finset V} {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ}
    (hsupp : rt.phaseSupport B D h) (S : Finset (rt.Sample U)) :
    0 ≤ rt.acceptMass p D h S := by
  classical
  unfold acceptMass
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (p.nonneg ω) (rt.acceptWeight_nonneg B hsupp ω)

lemma acceptMass_le_prob (p : FinProb (rt.Sample U)) (B : BipartiteHost U)
    {D : Finset V} {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ}
    (hsupp : rt.phaseSupport B D h) (S : Finset (rt.Sample U)) :
    rt.acceptMass p D h S ≤ p.prob S := by
  classical
  unfold acceptMass
  calc
    (∑ ω ∈ S, p.mass ω * rt.acceptWeight D h ω)
        ≤ ∑ ω ∈ S, p.mass ω * 1 := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (rt.acceptWeight_le_one B hsupp ω) (p.nonneg ω)
    _ = p.prob S := by simp [FinProb.prob]

lemma acceptMass_self (p : FinProb (rt.Sample U))
    {h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ}
    (S : Finset (rt.Sample U)) :
    rt.acceptMass p rt.I h S = p.prob S := by
  classical
  unfold acceptMass
  simp [rt.acceptWeight_self, FinProb.prob]

/-- The full map `V → U` determined by a phase sample. -/
noncomputable def fullMap (ω : rt.Sample U) : V → U :=
  fun v =>
    if h : v ∈ rt.I then ω.1 ⟨v, h⟩ else
      ω.2 ⟨v, by
        by_contra hvR
        exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvR⟩)⟩

lemma fullMap_inner {u : ↥rt.I} (ω : rt.Sample U) :
    rt.fullMap ω u.1 = ω.1 u := by
  have hv : u.1 ∈ rt.I := u.2
  have hsub : (⟨u.1, hv⟩ : ↥rt.I) = u := Subtype.ext rfl
  simp [fullMap, hv, hsub]

lemma fullMap_root {r : ↥rt.R} (ω : rt.Sample U) :
    rt.fullMap ω r.1 = ω.2 r := by
  classical
  have hrI : r.1 ∉ rt.I := by
    rw [LeafRootedTree.mem_I]
    exact fun h => h r.2
  simp [fullMap, hrI]

/-- The sample is a class-preserving embedding of the whole tree. -/
def IsGlobalEmbedding (B : BipartiteHost U) (ω : rt.Sample U) : Prop :=
  IsClassHom rt.G rt.colour B (rt.fullMap ω) ∧ Function.Injective (rt.fullMap ω)

lemma IsGlobalEmbedding.injective_inner {B : BipartiteHost U} {ω : rt.Sample U}
    (h : rt.IsGlobalEmbedding B ω) : Function.Injective ω.1 := by
  intro u v huv
  have hfun : rt.fullMap ω u.1 = rt.fullMap ω v.1 := by
    rw [rt.fullMap_inner, rt.fullMap_inner, huv]
  exact Subtype.ext (h.2 hfun)

lemma IsGlobalEmbedding.injective_root {B : BipartiteHost U} {ω : rt.Sample U}
    (h : rt.IsGlobalEmbedding B ω) : Function.Injective ω.2 := by
  intro r s hrs
  have hfun : rt.fullMap ω r.1 = rt.fullMap ω s.1 := by
    rw [rt.fullMap_root, rt.fullMap_root, hrs]
  exact Subtype.ext (h.2 hfun)

end LeafRootedTree

end LeafCondition
