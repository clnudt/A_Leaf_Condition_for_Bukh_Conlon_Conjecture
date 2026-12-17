import LeafCondition.PhaseDefs
import LeafCondition.TreeInjectiveMain
import Mathlib

/-!
# The initial phase

For `D = I` the only condition is injectivity of `X_I`; this follows from the
tree-homomorphism injectivity bound.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma phaseCoords_I_injective_iff (ω : rt.Sample U) :
    Function.Injective (rt.phaseCoords rt.I (Finset.Subset.refl rt.I) ω) ↔
      Function.Injective ω.1 := by
  classical
  constructor
  · intro h x y hxy
    have h' : rt.phaseCoords rt.I (Finset.Subset.refl rt.I) ω (Sum.inl x) =
        rt.phaseCoords rt.I (Finset.Subset.refl rt.I) ω (Sum.inl y) := by
      exact hxy
    exact Sum.inl.inj (h h')
  · intro h z1 z2 hz
    cases z1 with
    | inl x =>
        cases z2 with
        | inl y =>
            have hxy : ω.1 x = ω.1 y := hz
            exact congrArg Sum.inl (h hxy)
        | inr r =>
            exfalso
            have hI : rt.I \ rt.I = ∅ := by simp
            have hR : rt.Rset (rt.I \ rt.I) = ∅ := by rw [hI, rt.Rset_empty]
            have hr : r.1 ∈ (∅ : Finset V) := by
              rw [← hR]
              exact r.2
            exact (Finset.notMem_empty r.1) hr
    | inr r =>
        exfalso
        have hI : rt.I \ rt.I = ∅ := by simp
        have hR : rt.Rset (rt.I \ rt.I) = ∅ := by rw [hI, rt.Rset_empty]
        have hr : r.1 ∈ (∅ : Finset V) := by
          rw [← hR]
          exact r.2
        exact (Finset.notMem_empty r.1) hr

lemma phaseEventPred_I_iff (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (τ : ℝ) (ω : rt.Sample U) :
    rt.phaseEventPred B hpos hE rt.I (Finset.Subset.refl rt.I) K h τ ω ↔
      Function.Injective ω.1 := by
  unfold phaseEventPred
  constructor
  · intro hω
    exact (rt.phaseCoords_I_injective_iff ω).mp hω.1
  · intro hω
    refine ⟨(rt.phaseCoords_I_injective_iff ω).mpr hω, ?_⟩
    intro J hJ
    rw [rt.components_self] at hJ
    exact (Finset.notMem_empty J hJ).elim

lemma innerPhaseLaw_phaseEvent_self_prob (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ) (τ : ℝ) :
    (rt.innerPhaseLaw B hpos hE rt.I K).prob
        (rt.phaseEvent B hpos hE rt.I (Finset.Subset.refl rt.I) K h τ) =
      (rt.innerLaw B hpos hE).prob
        (Finset.univ.filter (fun x : ↥rt.I → U => Function.Injective x)) := by
  classical
  let pI := rt.innerPhaseLaw B hpos hE rt.I K
  let S : Finset (↥rt.I → U) :=
    Finset.univ.filter (fun x : ↥rt.I → U => Function.Injective x)
  have hset : rt.phaseEvent B hpos hE rt.I (Finset.Subset.refl rt.I) K h τ =
      Finset.univ.filter (fun ω : rt.Sample U => Prod.fst ω ∈ S) := by
    ext ω
    have hphaseeq : rt.phaseEvent B hpos hE rt.I (Finset.Subset.refl rt.I) K h τ =
        Finset.univ.filter (fun ω : rt.Sample U =>
          rt.phaseEventPred B hpos hE rt.I (Finset.Subset.refl rt.I) K h τ ω) := rfl
    rw [hphaseeq]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rt.phaseEventPred_I_iff]
  have hmap : pI.map Prod.fst = rt.innerLaw B hpos hE := by
    apply FinProb.ext
    intro x
    exact rt.phaseLaw_map_fst_mass B hpos rt.I K (rt.innerLaw B hpos hE) x
  calc
    pI.prob (rt.phaseEvent B hpos hE rt.I (Finset.Subset.refl rt.I) K h τ)
        = pI.prob (Finset.univ.filter (fun ω : rt.Sample U => Prod.fst ω ∈ S)) := by
            rw [hset]
    _ = (pI.map Prod.fst).prob S := by
          rw [FinProb.prob_map]
    _ = (rt.innerLaw B hpos hE).prob S := by rw [hmap]

lemma innerLaw_injective_prob_ge (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hκ1 : 1 ≤ κ) (hm : 1 ≤ rt.m)
    (hbound : 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / B.avgDegree ≤ 1 / 2) :
    1 / 2 ≤ (rt.innerLaw B hpos hE).prob
      (Finset.univ.filter (fun x : ↥rt.I → U => Function.Injective x)) := by
  classical
  let HI : SimpleGraph ↥rt.I := rt.G.induce (↑rt.I : Set V)
  let colI : ↥rt.I → Bool := fun x => rt.colour x.1
  have hHI : HI.IsTree := rt.isTree_induce_I
  have hcolI : ∀ {u v : ↥rt.I}, HI.Adj u v → colI u ≠ colI v := by
    intro u v huv
    exact rt.colour_proper huv
  have hcard : Fintype.card ↥rt.I = rt.m := by
    exact Fintype.card_coe rt.I
  have hgood := treeHomLaw_good_prob (V := U) rt.m hm
    (W := ↥rt.I) (H := HI) hHI hcard colI hcolI B hpos hE
    (κ := κ) hNr hn hκ1 (∅ : Finset U)
  have hEq := treeHomLaw_injective_avoid_eq_good HI hHI colI hcolI B hpos hE
    (∅ : Finset U)
  have hset : (Finset.univ.filter (fun f : ↥rt.I → U =>
        Function.Injective f ∧ ∀ w : ↥rt.I, f w ∉ (∅ : Finset U))) =
      Finset.univ.filter (fun x : ↥rt.I → U => Function.Injective x) := by
    ext f
    simp
  have hbound' : 1 - 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 * ((0 : ℕ) + 1) / B.avgDegree ≤
      (rt.innerLaw B hpos hE).prob
        (Finset.univ.filter (fun x : ↥rt.I → U => Function.Injective x)) := by
    have hgood' := hgood
    rw [← hEq, hset] at hgood'
    exact hgood'
  have hhalf : (1 : ℝ) - 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / B.avgDegree ≥ 1 / 2 := by
    have h' : 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 * (((0 : ℕ) : ℝ) + 1) /
        B.avgDegree = 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / B.avgDegree := by ring
    linarith
  have hbound'' : 1 - 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / B.avgDegree ≤
      (rt.innerLaw B hpos hE).prob
        (Finset.univ.filter (fun x : ↥rt.I → U => Function.Injective x)) := by
    simpa using hbound'
  linarith

noncomputable def defaultU (B : BipartiteHost U) (hn : 0 < B.n) : U :=
  Classical.choice (Fintype.card_pos_iff.mp hn)

noncomputable def initialKernel (B : BipartiteHost U) (hn : 0 < B.n) :
    (J : Finset V) → RootKernel (U := U) rt J :=
  fun J _ =>
    FinProb.pure (fun _ : ↥(rt.Rset J) => defaultU B hn)

noncomputable def initialH :
    (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ :=
  fun _ _ _ _ => 0

theorem initialPhase (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hκ1 : 1 ≤ κ) (hm : 1 ≤ rt.m)
    (hbound : 2 * (κ : ℝ) * (rt.m : ℝ) ^ 2 / B.avgDegree ≤ 1 / 2) :
    rt.IsPhase B hpos hE rt.I (Finset.Subset.refl rt.I)
      (rt.initialKernel B hn) rt.initialH (1 / (B.n : ℝ)) 1 (1 / 2) := by
  classical
  have hδ : (0 : ℝ) ≤ 1 / (B.n : ℝ) := by
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  refine ⟨by norm_num, by norm_num, hδ, ?_, ?_, ?_⟩
  · intro J hJ
    rw [rt.components_self] at hJ
    exact (Finset.notMem_empty J hJ).elim
  · intro J hJ
    rw [rt.components_self] at hJ
    exact (Finset.notMem_empty J hJ).elim
  · have hprob := rt.innerPhaseLaw_phaseEvent_self_prob B hpos hE
      (rt.initialKernel B hn) rt.initialH 1
    rw [hprob]
    exact rt.innerLaw_injective_prob_ge B hpos hE hNr hn hκ1 hm hbound

end LeafRootedTree

end LeafCondition
