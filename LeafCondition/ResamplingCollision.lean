import LeafCondition.PhaseMarginalLoss
import Mathlib

/-!
# Collision estimates for the resampled selected roots

The two selected roots are drawn from the resampling kernel `Q`.  Their atoms
are bounded by `δ / τ` (`hatPi_atom_le`) and the probability that the two
selected values coincide is at most `δ / τ` (`hatPi_sq_sum_le`).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The two selected roots collide iff the two resampled values coincide. -/
noncomputable def selectedPairCollisionEvent (Uset : Finset V) (yI : ↥rt.I) :
    Finset (rt.ResampleData U Uset yI) :=
  Finset.univ.filter (fun p =>
    match p.1 with
    | none => False
    | some _ => p.2.1 = p.2.2)

lemma mem_selectedPairCollisionEvent {Uset : Finset V} {yI : ↥rt.I}
    {p : rt.ResampleData U Uset yI} :
    p ∈ rt.selectedPairCollisionEvent Uset yI ↔
      (match p.1 with | none => False | some _ => p.2.1 = p.2.2) := by
  simp [selectedPairCollisionEvent]

lemma sum_sq_eq_diag (f : U → ℝ) :
    (∑ a : U, (f a) ^ 2) =
      ∑ a1 : U, ∑ a2 : U, if a1 = a2 then f a1 * f a2 else 0 := by
  classical
  symm
  apply Finset.sum_congr rfl
  intro a1 _
  rw [Finset.sum_eq_single a1]
  · simp [sq]
  · intro a2 _ hne
    rw [if_neg (Ne.symm hne)]
  · intro h
    simp at h

lemma sum_mul_indicator (f : U → ℝ) (A : Finset U) :
    (∑ a : U, f a * (if a ∈ A then 1 else 0)) = ∑ a ∈ A, f a := by
  classical
  have h1 : (∑ a : U, f a * (if a ∈ A then 1 else 0)) =
      ∑ a : U, if a ∈ A then f a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a ∈ A <;> simp [h]
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext a
  simp

lemma hitSet_double_sum_le (δ τ : ℝ) (hat : U → ℝ) (hnn : ∀ a : U, 0 ≤ hat a)
    (hsum : (∑ a : U, hat a) = 1) (hatom : ∀ a : U, hat a ≤ δ / τ)
    (A : Finset U) :
    (∑ a1 : U, ∑ a2 : U, if a1 ∈ A ∨ a2 ∈ A then hat a1 * hat a2 else 0)
      ≤ 2 * (A.card : ℝ) * (δ / τ) := by
  classical
  have hpoint : ∀ a1 a2 : U,
      (if a1 ∈ A ∨ a2 ∈ A then hat a1 * hat a2 else 0) ≤
        hat a1 * hat a2 * ((if a1 ∈ A then 1 else 0) + (if a2 ∈ A then 1 else 0)) := by
    intro a1 a2
    have hnn12 : 0 ≤ hat a1 * hat a2 := mul_nonneg (hnn a1) (hnn a2)
    by_cases h1 : a1 ∈ A <;> by_cases h2 : a2 ∈ A <;> simp [h1, h2] <;> nlinarith
  have hle : (∑ a1 : U, ∑ a2 : U, if a1 ∈ A ∨ a2 ∈ A then hat a1 * hat a2 else 0) ≤
      ∑ a1 : U, ∑ a2 : U,
        hat a1 * hat a2 * ((if a1 ∈ A then 1 else 0) + (if a2 ∈ A then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro a1 _
    apply Finset.sum_le_sum
    intro a2 _
    exact hpoint a1 a2
  have hterm1 : (∑ a1 : U, ∑ a2 : U,
        hat a1 * hat a2 * (if a1 ∈ A then 1 else 0)) =
      (∑ a1 : U, hat a1 * (if a1 ∈ A then 1 else 0)) * (∑ a2 : U, hat a2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a2 _
    ring
  have hterm2 : (∑ a1 : U, ∑ a2 : U,
        hat a1 * hat a2 * (if a2 ∈ A then 1 else 0)) =
      (∑ a1 : U, hat a1) * (∑ a2 : U, hat a2 * (if a2 ∈ A then 1 else 0)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a2 _
    ring
  have hsplit : (∑ a1 : U, ∑ a2 : U,
        hat a1 * hat a2 * ((if a1 ∈ A then 1 else 0) + (if a2 ∈ A then 1 else 0))) =
      (∑ a1 : U, ∑ a2 : U, hat a1 * hat a2 * (if a1 ∈ A then 1 else 0)) +
        (∑ a1 : U, ∑ a2 : U, hat a1 * hat a2 * (if a2 ∈ A then 1 else 0)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hA_le : (∑ a ∈ A, hat a) ≤ (A.card : ℝ) * (δ / τ) := by
    calc
      (∑ a ∈ A, hat a) ≤ ∑ _a ∈ A, (δ / τ) := Finset.sum_le_sum (fun a _ => hatom a)
      _ = (A.card : ℝ) * (δ / τ) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ a1 : U, ∑ a2 : U, if a1 ∈ A ∨ a2 ∈ A then hat a1 * hat a2 else 0)
        ≤ ∑ a1 : U, ∑ a2 : U,
            hat a1 * hat a2 * ((if a1 ∈ A then 1 else 0) + (if a2 ∈ A then 1 else 0)) := hle
    _ = (∑ a1 : U, ∑ a2 : U, hat a1 * hat a2 * (if a1 ∈ A then 1 else 0)) +
          (∑ a1 : U, ∑ a2 : U, hat a1 * hat a2 * (if a2 ∈ A then 1 else 0)) := hsplit
    _ = (∑ a1 : U, hat a1 * (if a1 ∈ A then 1 else 0)) * (∑ a2 : U, hat a2) +
          (∑ a1 : U, hat a1) * (∑ a2 : U, hat a2 * (if a2 ∈ A then 1 else 0)) := by
          rw [hterm1, hterm2]
    _ = (∑ a ∈ A, hat a) * 1 + 1 * (∑ a ∈ A, hat a) := by
          simp only [sum_mul_indicator, hsum]
    _ = 2 * (∑ a ∈ A, hat a) := by ring
    _ ≤ 2 * ((A.card : ℝ) * (δ / τ)) := by linarith
    _ = 2 * (A.card : ℝ) * (δ / τ) := by ring

lemma resamplingLaw_prob_pred_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (P : U → U → Prop) [DecidableRel P] (Bnd : ℝ) (hBnd : 0 ≤ Bnd)
    (hP : ∀ z : ↥(rt.Bset Uset \ {yI.1}) → U,
      z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b →
      (∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then
          (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a1) *
            (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a2) else 0) ≤ Bnd) :
    (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f b hF).prob
      (Finset.univ.filter (fun p : rt.ResampleData U Uset yI =>
        match p.1 with
        | none => False
        | some _ => P p.2.1 p.2.2)) ≤ Bnd := by
  classical
  let Z := ↥(rt.Bset Uset \ {yI.1}) → U
  let Γ := rt.Gamma B hpos hE D K h hU yI hyB τ f b
  let R := rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    f b hF
  let hat : Z → U → ℝ := fun z a =>
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a
  let cZ : Z → ℝ := fun z => rt.condZ_WX B hpos hE D K hU yI f b z
  have hQ_eq : ∀ (z : Z) (a1 a2 : U),
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 =
        if z ∈ Γ then cZ z * hat z a1 * hat z a2 else 0 := by
    intro z a1 a2
    rfl
  have hR_some : ∀ (z : Z) (a1 a2 : U), R.mass (some z, a1, a2) =
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
    intro z a1 a2
    rfl
  have hsum :
      (∑ p ∈ Finset.univ.filter (fun p : rt.ResampleData U Uset yI =>
          match p.1 with | none => False | some _ => P p.2.1 p.2.2), R.mass p) =
      ∑ z : Z, ∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0 := by
    rw [Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_option]
    simp only [if_false, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a1 _
    apply Finset.sum_congr rfl
    intro a2 _
    rw [hR_some z a1 a2]
    by_cases h : P a1 a2 <;> simp [h]
  rw [FinProb.prob, hsum]
  have hQ_zero : ∀ z : Z, z ∉ Γ → ∀ a1 a2 : U,
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 = 0 := by
    intro z hz a1 a2
    rw [hQ_eq z a1 a2]
    simp [hz]
  have hQ_mem : ∀ z : Z, z ∈ Γ → ∀ a1 a2 : U,
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 =
        cZ z * hat z a1 * hat z a2 := by
    intro z hz a1 a2
    rw [hQ_eq z a1 a2]
    simp [hz]
  have hΓsum :
      (∑ z : Z, ∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0) =
      ∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then cZ z * hat z a1 * hat z a2 else 0 := by
    have hzero_out : ∀ z ∈ (Finset.univ : Finset Z), z ∉ Γ →
        (∑ a1 : U, ∑ a2 : U,
          if P a1 a2 then
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0) = 0 := by
      intro z _ hz
      apply Finset.sum_eq_zero
      intro a1 _
      apply Finset.sum_eq_zero
      intro a2 _
      rw [hQ_zero z hz a1 a2]
      simp
    calc
      (∑ z : Z, ∑ a1 : U, ∑ a2 : U,
          if P a1 a2 then
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0)
          = ∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
              if P a1 a2 then
                rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0 := by
            symm
            exact Finset.sum_subset (Finset.subset_univ Γ) hzero_out
      _ = ∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
              if P a1 a2 then cZ z * hat z a1 * hat z a2 else 0 := by
            apply Finset.sum_congr rfl
            intro z hz
            apply Finset.sum_congr rfl
            intro a1 _
            apply Finset.sum_congr rfl
            intro a2 _
            rw [hQ_mem z hz a1 a2]
  rw [hΓsum]
  have hinner : ∀ z : Z, z ∈ Γ →
      (∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then cZ z * hat z a1 * hat z a2 else 0) ≤
        cZ z * Bnd := by
    intro z hz
    have hfac :
        (∑ a1 : U, ∑ a2 : U,
          if P a1 a2 then cZ z * hat z a1 * hat z a2 else 0) =
        cZ z * (∑ a1 : U, ∑ a2 : U,
          if P a1 a2 then hat z a1 * hat z a2 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a2 _
      by_cases h : P a1 a2
      · simp [h]
        ring
      · simp [h]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (hP z hz)
      (rt.condZ_WX_nonneg B hpos hE D K hU yI f b z)
  have hstep :
      (∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then cZ z * hat z a1 * hat z a2 else 0) ≤
      ∑ z ∈ Γ, cZ z * Bnd := by
    apply Finset.sum_le_sum
    intro z hz
    exact hinner z hz
  have hcond_sum : (∑ z ∈ Γ, cZ z) ≤ 1 := by
    have hprob : (∑ z ∈ Γ, cZ z) =
        (rt.condZLaw B hpos hE D K hU yI f b hF).prob Γ := by
      rw [FinProb.prob]
      apply Finset.sum_congr rfl
      intro z _
      exact (rt.condZLaw_mass B hpos hE D K hU yI f b hF z).symm
    rw [hprob]
    exact (rt.condZLaw B hpos hE D K hU yI f b hF).prob_le_one Γ
  calc
    (∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
        if P a1 a2 then cZ z * hat z a1 * hat z a2 else 0)
        ≤ ∑ z ∈ Γ, cZ z * Bnd := hstep
    _ = Bnd * ∑ z ∈ Γ, cZ z := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ ≤ Bnd * 1 := mul_le_mul_of_nonneg_left hcond_sum hBnd
    _ = Bnd := by ring

lemma resamplingLaw_prob_selectedPairCollision_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b)) :
    (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f b hF).prob (rt.selectedPairCollisionEvent Uset yI) ≤ δ / τ := by
  classical
  have hτ : 0 < τ := hphase.1
  have hδ : 0 ≤ δ := hphase.2.2.1
  have hδτ_nonneg : 0 ≤ δ / τ := div_nonneg hδ (le_of_lt hτ)
  let Z := ↥(rt.Bset Uset \ {yI.1}) → U
  let Γ := rt.Gamma B hpos hE D K h hU yI hyB τ f b
  let R := rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    f b hF
  let hat : Z → U → ℝ := fun z a =>
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a
  let cZ : Z → ℝ := fun z => rt.condZ_WX B hpos hE D K hU yI f b z
  have hQ_eq : ∀ (z : Z) (a1 a2 : U),
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 =
        if z ∈ Γ then cZ z * hat z a1 * hat z a2 else 0 := by
    intro z a1 a2
    rfl
  have hR_some : ∀ (z : Z) (a1 a2 : U), R.mass (some z, a1, a2) =
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
    intro z a1 a2
    rfl
  have hsum : (∑ p ∈ rt.selectedPairCollisionEvent Uset yI, R.mass p) =
      ∑ z : Z, ∑ a1 : U, ∑ a2 : U,
        if a1 = a2 then
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0 := by
    rw [show rt.selectedPairCollisionEvent Uset yI =
        Finset.univ.filter (fun p : rt.ResampleData U Uset yI =>
          match p.1 with | none => False | some _ => p.2.1 = p.2.2) from rfl]
    rw [Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_option]
    simp only [if_false, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a1 _
    apply Finset.sum_congr rfl
    intro a2 _
    rw [hR_some z a1 a2]
    by_cases h12 : a1 = a2 <;> simp [h12]
  rw [FinProb.prob, hsum]
  have hQ_zero : ∀ z : Z, z ∉ Γ → ∀ a1 a2 : U,
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 = 0 := by
    intro z hz a1 a2
    rw [hQ_eq z a1 a2]
    simp [hz]
  have hQ_mem : ∀ z : Z, z ∈ Γ → ∀ a1 a2 : U,
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 =
        cZ z * hat z a1 * hat z a2 := by
    intro z hz a1 a2
    rw [hQ_eq z a1 a2]
    simp [hz]
  have hΓsum :
      (∑ z : Z, ∑ a1 : U, ∑ a2 : U,
        if a1 = a2 then
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0) =
      ∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
        if a1 = a2 then cZ z * hat z a1 * hat z a2 else 0 := by
    have hzero_out : ∀ z ∈ (Finset.univ : Finset Z), z ∉ Γ →
        (∑ a1 : U, ∑ a2 : U,
          if a1 = a2 then
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0) = 0 := by
      intro z _ hz
      apply Finset.sum_eq_zero
      intro a1 _
      apply Finset.sum_eq_zero
      intro a2 _
      rw [hQ_zero z hz a1 a2]
      simp
    calc
      (∑ z : Z, ∑ a1 : U, ∑ a2 : U,
          if a1 = a2 then
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0)
          = ∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
              if a1 = a2 then
                rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 else 0 := by
            symm
            exact Finset.sum_subset (Finset.subset_univ Γ) hzero_out
      _ = ∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
              if a1 = a2 then cZ z * hat z a1 * hat z a2 else 0 := by
            apply Finset.sum_congr rfl
            intro z hz
            apply Finset.sum_congr rfl
            intro a1 _
            apply Finset.sum_congr rfl
            intro a2 _
            rw [hQ_mem z hz a1 a2]
  rw [hΓsum]
  have hinner : ∀ z : Z, z ∈ Γ →
      (∑ a1 : U, ∑ a2 : U,
        if a1 = a2 then cZ z * hat z a1 * hat z a2 else 0) ≤
        cZ z * (δ / τ) := by
    intro z hz
    have hfac :
        (∑ a1 : U, ∑ a2 : U,
          if a1 = a2 then cZ z * hat z a1 * hat z a2 else 0) =
        cZ z * (∑ a1 : U, ∑ a2 : U,
          if a1 = a2 then hat z a1 * hat z a2 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a2 _
      by_cases h12 : a1 = a2
      · simp [h12]
        ring
      · simp [h12]
    rw [hfac]
    have hsq : (∑ a1 : U, ∑ a2 : U,
          if a1 = a2 then hat z a1 * hat z a2 else 0) =
        ∑ a : U, (hat z a) ^ 2 := by
      exact (sum_sq_eq_diag (hat z)).symm
    rw [hsq]
    have hAtom := rt.hatPi_sq_sum_le B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB f b z hz
    exact mul_le_mul_of_nonneg_left hAtom
      (rt.condZ_WX_nonneg B hpos hE D K hU yI f b z)
  have hstep :
      (∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
        if a1 = a2 then cZ z * hat z a1 * hat z a2 else 0) ≤
      ∑ z ∈ Γ, cZ z * (δ / τ) := by
    apply Finset.sum_le_sum
    intro z hz
    exact hinner z hz
  have hcond_sum : (∑ z ∈ Γ, cZ z) ≤ 1 := by
    have hprob : (∑ z ∈ Γ, cZ z) =
        (rt.condZLaw B hpos hE D K hU yI f b hF).prob Γ := by
      rw [FinProb.prob]
      apply Finset.sum_congr rfl
      intro z _
      exact (rt.condZLaw_mass B hpos hE D K hU yI f b hF z).symm
    rw [hprob]
    exact (rt.condZLaw B hpos hE D K hU yI f b hF).prob_le_one Γ
  calc
    (∑ z ∈ Γ, ∑ a1 : U, ∑ a2 : U,
        if a1 = a2 then cZ z * hat z a1 * hat z a2 else 0)
        ≤ ∑ z ∈ Γ, cZ z * (δ / τ) := hstep
    _ = (δ / τ) * ∑ z ∈ Γ, cZ z := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ ≤ (δ / τ) * 1 := mul_le_mul_of_nonneg_left hcond_sum hδτ_nonneg
    _ = δ / τ := by ring

noncomputable def selectedRootHitSetEvent (A : Finset U) (Uset : Finset V)
    (yI : ↥rt.I) : Finset (rt.ResampleData U Uset yI) :=
  Finset.univ.filter (fun p =>
    match p.1 with
    | none => False
    | some _ => p.2.1 ∈ A ∨ p.2.2 ∈ A)

lemma mem_selectedRootHitSetEvent {A : Finset U} {Uset : Finset V} {yI : ↥rt.I}
    {p : rt.ResampleData U Uset yI} :
    p ∈ rt.selectedRootHitSetEvent A Uset yI ↔
      (match p.1 with | none => False | some _ => p.2.1 ∈ A ∨ p.2.2 ∈ A) := by
  simp [selectedRootHitSetEvent]

lemma resamplingLaw_prob_hit_set_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (A : Finset U) :
    (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f b hF).prob (rt.selectedRootHitSetEvent A Uset yI) ≤
      2 * (A.card : ℝ) * (δ / τ) := by
  classical
  have hτ : 0 < τ := hphase.1
  have hδ : 0 ≤ δ := hphase.2.2.1
  have hδτ_nonneg : 0 ≤ δ / τ := div_nonneg hδ (le_of_lt hτ)
  have hcard : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hBnd : 0 ≤ 2 * (A.card : ℝ) * (δ / τ) :=
    mul_nonneg (mul_nonneg (by norm_num) hcard) hδτ_nonneg
  have hP : ∀ z : ↥(rt.Bset Uset \ {yI.1}) → U,
      z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b →
      (∑ a1 : U, ∑ a2 : U,
        if a1 ∈ A ∨ a2 ∈ A then
          (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a1) *
            (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a2) else 0)
      ≤ 2 * (A.card : ℝ) * (δ / τ) := by
    intro z hz
    exact hitSet_double_sum_le δ τ
      (fun a : U => rt.hatPi B hpos hE D K h hU uI yI hyB f b z a)
      (fun a => rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB f b z a)
      (rt.hatPi_sum B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z hz)
      (fun a => rt.hatPi_atom_le B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB f b z a hz)
      A
  have h := rt.resamplingLaw_prob_pred_le (D := D) (hDI := hDI)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB f b hF
    (P := fun a1 a2 : U => a1 ∈ A ∨ a2 ∈ A)
    (Bnd := 2 * (A.card : ℝ) * (δ / τ)) hBnd hP
  rw [show rt.selectedRootHitSetEvent A Uset yI =
      Finset.univ.filter (fun p : rt.ResampleData U Uset yI =>
        match p.1 with | none => False | some _ => p.2.1 ∈ A ∨ p.2.2 ∈ A) from rfl]
  exact h

end LeafRootedTree

end LeafCondition
