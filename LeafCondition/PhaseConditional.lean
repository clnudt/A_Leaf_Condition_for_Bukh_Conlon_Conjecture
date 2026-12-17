import LeafCondition.PhaseGeometry
import LeafCondition.PhaseMarginal
import LeafCondition.PhaseInterface
import LeafCondition.TreeMarginal
import Mathlib

/-!
# Conditional probabilities for the interface law

The events `W_U = f`, `Z = z`, `X_u = a`, `X_y = b` and the conditional form of
the interface law.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Conditional probability of `t` given `s`, totalised at zero denominator. -/
noncomputable def condProb {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) : ℝ :=
  p.prob (s ∩ t) / p.prob s

lemma condProb_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) : 0 ≤ condProb p s t := by
  unfold condProb
  exact div_nonneg (p.prob_nonneg _) (p.prob_nonneg _)

lemma prob_inter_eq_zero_of_prob_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) {s t : Finset α} (h : p.prob s = 0) :
    p.prob (s ∩ t) = 0 := by
  have hle : p.prob (s ∩ t) ≤ p.prob s :=
    p.prob_mono (by
      intro x hx
      exact (Finset.mem_inter.mp hx).1)
  have hnonneg : 0 ≤ p.prob (s ∩ t) := p.prob_nonneg _
  linarith

lemma condProb_inter {α : Type*} [Fintype α] [DecidableEq α] (p : FinProb α)
    (s t u : Finset α) :
    condProb p s (t ∩ u) = condProb p s t * condProb p (s ∩ t) u := by
  classical
  have hset : s ∩ (t ∩ u) = (s ∩ t) ∩ u := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have hA : p.prob (s ∩ (t ∩ u)) = p.prob ((s ∩ t) ∩ u) := by rw [hset]
  unfold condProb
  by_cases hs : p.prob s = 0
  · simp [hs]
  · by_cases hst : p.prob (s ∩ t) = 0
    · have hstu : p.prob ((s ∩ t) ∩ u) = 0 :=
        prob_inter_eq_zero_of_prob_eq_zero p hst
      rw [hA, hstu]
      simp [hs, hst, hstu]
    · rw [hA]
      field_simp [hs, hst]

lemma prob_inter_eq_prob_mul_condProb {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) :
    p.prob (s ∩ t) = p.prob s * condProb p s t := by
  classical
  by_cases hs : p.prob s = 0
  · have h1 : p.prob (s ∩ t) = 0 := prob_inter_eq_zero_of_prob_eq_zero p hs
    rw [h1]
    simp [hs]
  · unfold condProb
    field_simp [hs]

lemma prob_eq_sum_prob_fiber {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (p : FinProb α) (E : Finset α) (W : α → ι) :
    p.prob E = ∑ i : ι, p.prob (E ∩ Finset.univ.filter (fun a => W a = i)) := by
  classical
  calc
    p.prob E = ∑ a ∈ E, p.mass a := rfl
    _ = ∑ i : ι, ∑ a ∈ E with W a = i, p.mass a :=
        (Finset.sum_fiberwise E W (fun a => p.mass a)).symm
    _ = ∑ i : ι, p.prob (E ∩ Finset.univ.filter (fun a => W a = i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hset : E ∩ Finset.univ.filter (fun a => W a = i) =
            E.filter (fun a => W a = i) := by
          ext a
          simp
        rw [FinProb.prob, hset]

lemma condProb_eq_sum_condProb_fiber {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (p : FinProb α) (s E : Finset α) (X : α → ι) :
    condProb p s E =
      ∑ i : ι, condProb p s (E ∩ Finset.univ.filter (fun a => X a = i)) := by
  classical
  unfold condProb
  rw [← Finset.sum_div]
  congr 1
  rw [prob_eq_sum_prob_fiber p (s ∩ E) X]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext a
  simp [and_assoc, and_left_comm, and_right_comm]

lemma condExpect_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s : Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ p.condExpect s f := by
  unfold FinProb.condExpect
  refine div_nonneg ?_ (p.prob_nonneg s)
  exact Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (hf a)

lemma condExpect_mono {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s : Finset α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    p.condExpect s f ≤ p.condExpect s g := by
  unfold FinProb.condExpect
  by_cases hden : p.prob s = 0
  · simp [hden]
  · have hdenpos : 0 < p.prob s :=
      lt_of_le_of_ne (p.prob_nonneg s) (Ne.symm hden)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hdenpos)
    refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

lemma condExpect_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) :
    p.condExpect s (fun a => if a ∈ t then 1 else 0) = condProb p s t := by
  unfold FinProb.condExpect condProb
  congr 1
  have hsum : (∑ a ∈ s, p.mass a * (if a ∈ t then 1 else 0)) =
      ∑ a ∈ s, (if a ∈ t then p.mass a else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ t <;> simp [ha]
  have hfilter : s.filter (fun a => a ∈ t) = s ∩ t := by
    ext a
    simp [Finset.mem_inter]
  rw [hsum, ← Finset.sum_filter, hfilter]
  rfl

lemma condExpect_eq_sum_indicator {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (p : FinProb α) (s : Finset α)
    (g : α → ℝ) (X : α → ι) :
    p.condExpect s g =
      ∑ i : ι, p.condExpect s
        (fun a => g a * (if X a = i then 1 else 0)) := by
  classical
  unfold FinProb.condExpect
  by_cases hs : p.prob s = 0
  · simp [hs]
  · rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    symm
    calc
      (∑ i : ι, p.mass a * (g a * (if X a = i then 1 else 0))) =
          ∑ i : ι, (p.mass a * g a) * (if X a = i then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (p.mass a * g a) * (∑ i : ι, if X a = i then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ = p.mass a * g a := by
            have h1 : (∑ i : ι, if X a = i then (1 : ℝ) else 0) = 1 := by
              rw [Fintype.sum_eq_single (X a)]
              · simp
              · intro i hi
                simp [Ne.symm hi]
            rw [h1, mul_one]

lemma ordering_loss {Z : Type*} [Fintype Z] [DecidableEq Z]
    (μ : FinProb Z) (Γ : Finset Z) (θ : Z → ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.prob (Γ.filter (fun z => μ.prob (Γ.filter (fun z' => θ z ≤ θ z')) < ε)) ≤ ε := by
  classical
  let S : Finset Z :=
    Γ.filter (fun z => μ.prob (Γ.filter (fun z' => θ z ≤ θ z')) < ε)
  change μ.prob S ≤ ε
  by_cases hS : S.Nonempty
  · obtain ⟨z0, hz0S, hmin⟩ := Finset.exists_min_image S θ hS
    have hSsub : S ⊆ Γ.filter (fun z' => θ z0 ≤ θ z') := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hmin z hz⟩
    have hcond : μ.prob (Γ.filter (fun z' => θ z0 ≤ θ z')) < ε :=
      (Finset.mem_filter.mp hz0S).2
    have hle : μ.prob S ≤ μ.prob (Γ.filter (fun z' => θ z0 ≤ θ z')) :=
      μ.prob_mono hSsub
    exact le_of_lt (lt_of_le_of_lt hle hcond)
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hSempty]
    simp [hε.le]

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The event `W_U = f`. -/
noncomputable def eventW (D : Finset V) {Uset : Finset V}
    (hU : Uset ∈ rt.components D) (f : ↥(rt.Rset Uset) → U) :
    Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U =>
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
      rt.rootBlockFunEquiv (U := U) Uset f)

/-- The event `Z = z`, where `Z = X_{B_U \ {y}}`. -/
noncomputable def eventZ (Uset : Finset V) (y : V)
    (z : ↥(rt.Bset Uset \ {y}) → U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U => rt.zOnB Uset y ω.1 = z)

/-- The event `X_{u} = a`. -/
noncomputable def eventXu (uI : ↥rt.I) (a : U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U => ω.1 uI = a)

/-- The event `X_{y} = b`. -/
noncomputable def eventXy (yI : ↥rt.I) (b : U) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω : rt.Sample U => ω.1 yI = b)

lemma condProb_interface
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
    (f : ↥(rt.Rset Uset) → U) (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (a b : U) :
    condProb (rt.innerPhaseLaw B hpos hE D K)
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (rt.eventXu uI a ∩ rt.eventXy yI b) =
      condProb (rt.innerPhaseLaw B hpos hE D K)
          (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
          (rt.eventXu uI a) *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let W := rt.eventW D hU f
  let Zev := rt.eventZ Uset yI.1 z
  let E := W ∩ Zev
  let Xu := rt.eventXu uI a
  let Xy := rt.eventXy yI b
  have h := rt.interface_unnormalized B hpos hE D K hU uI yI huU hyB huy A huA hyA
    hH1 hH2 hnoCross hUA hBA f z a b
  have hleft : (Finset.univ.filter (fun ω : rt.Sample U =>
        ω.1 uI = a ∧ ω.1 yI = b ∧
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
            rt.rootBlockFunEquiv (U := U) Uset f ∧
          rt.zOnB Uset yI.1 ω.1 = z)) = E ∩ (Xu ∩ Xy) := by
    ext ω
    dsimp only [E, W, Zev, Xu, Xy]
    unfold eventW eventZ eventXu eventXy
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hright : (Finset.univ.filter (fun ω : rt.Sample U =>
        ω.1 uI = a ∧
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
            rt.rootBlockFunEquiv (U := U) Uset f ∧
          rt.zOnB Uset yI.1 ω.1 = z)) = E ∩ Xu := by
    ext ω
    dsimp only [E, W, Zev, Xu]
    unfold eventW eventZ eventXu
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h' : p.prob (E ∩ (Xu ∩ Xy)) = p.prob (E ∩ Xu) *
      (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) := by
    have hh := h
    rw [hleft, hright] at hh
    exact hh
  unfold condProb
  rw [h']
  ring

noncomputable def pi
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U) : ℝ :=
  condProb (rt.innerPhaseLaw B hpos hE D K)
    (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z) (rt.eventXu uI a)

noncomputable def theta
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (b : U) : ℝ :=
  condProb (rt.innerPhaseLaw B hpos hE D K)
    (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z) (rt.eventXy yI b)

noncomputable def sigma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U) : ℝ :=
  condProb (rt.innerPhaseLaw B hpos hE D K) (rt.eventW D hU f) (rt.eventXy yI b)

noncomputable def condZ_W
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) : ℝ :=
  condProb (rt.innerPhaseLaw B hpos hE D K)
    (rt.eventW D hU f) (rt.eventZ Uset yI.1 z)

noncomputable def condZ_WX
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) : ℝ :=
  condProb (rt.innerPhaseLaw B hpos hE D K)
    (rt.eventW D hU f ∩ rt.eventXy yI b) (rt.eventZ Uset yI.1 z)

lemma condProb_Z_Xu
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U) :
    condProb (rt.innerPhaseLaw B hpos hE D K)
        (rt.eventW D hU f) (rt.eventZ Uset yI.1 z ∩ rt.eventXu uI a) =
      rt.condZ_W B hpos hE D K hU yI f z *
        rt.pi B hpos hE D K hU uI yI f z a := by
  classical
  simpa [condZ_W, pi] using
    condProb_inter (rt.innerPhaseLaw B hpos hE D K)
      (rt.eventW D hU f) (rt.eventZ Uset yI.1 z) (rt.eventXu uI a)

lemma condProb_Z_Xy
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (b : U) :
    condProb (rt.innerPhaseLaw B hpos hE D K)
        (rt.eventW D hU f) (rt.eventZ Uset yI.1 z ∩ rt.eventXy yI b) =
      rt.condZ_W B hpos hE D K hU yI f z *
        rt.theta B hpos hE D K hU yI f z b := by
  classical
  simpa [condZ_W, theta] using
    condProb_inter (rt.innerPhaseLaw B hpos hE D K)
      (rt.eventW D hU f) (rt.eventZ Uset yI.1 z) (rt.eventXy yI b)

lemma condProb_Xy_Z
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    condProb (rt.innerPhaseLaw B hpos hE D K)
        (rt.eventW D hU f) (rt.eventXy yI b ∩ rt.eventZ Uset yI.1 z) =
      rt.sigma B hpos hE D K hU yI f b *
        rt.condZ_WX B hpos hE D K hU yI f b z := by
  classical
  simpa [sigma, condZ_WX] using
    condProb_inter (rt.innerPhaseLaw B hpos hE D K)
      (rt.eventW D hU f) (rt.eventXy yI b) (rt.eventZ Uset yI.1 z)

lemma sigma_mul_condZ_WX
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    rt.sigma B hpos hE D K hU yI f b *
        rt.condZ_WX B hpos hE D K hU yI f b z =
      rt.condZ_W B hpos hE D K hU yI f z *
        rt.theta B hpos hE D K hU yI f z b := by
  classical
  have h1 := rt.condProb_Xy_Z B hpos hE D K hU yI f b z
  have h2 := rt.condProb_Z_Xy B hpos hE D K hU yI f z b
  have hcomm : rt.eventXy yI b ∩ rt.eventZ Uset yI.1 z =
      rt.eventZ Uset yI.1 z ∩ rt.eventXy yI b := by
    exact Finset.inter_comm _ _
  rw [← h1, hcomm, h2]

lemma pi_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U) :
    0 ≤ rt.pi B hpos hE D K hU uI yI f z a := by
  unfold pi
  exact condProb_nonneg _ _ _

lemma theta_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (b : U) :
    0 ≤ rt.theta B hpos hE D K hU yI f z b := by
  unfold theta
  exact condProb_nonneg _ _ _

lemma sigma_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U) :
    0 ≤ rt.sigma B hpos hE D K hU yI f b := by
  unfold sigma
  exact condProb_nonneg _ _ _

lemma condZ_W_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    0 ≤ rt.condZ_W B hpos hE D K hU yI f z := by
  unfold condZ_W
  exact condProb_nonneg _ _ _

lemma condZ_WX_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    0 ≤ rt.condZ_WX B hpos hE D K hU yI f b z := by
  unfold condZ_WX
  exact condProb_nonneg _ _ _

lemma blockEquiv_inl_eq_rootBlockFunEquiv_localW
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (ω : rt.Sample U) :
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
      rt.rootBlockFunEquiv (U := U) Uset (rt.localW Uset ω) := by
  classical
  ext r
  rw [LeafCondition.blockEquiv_apply]
  unfold rootBlockFunEquiv rootBlockEquiv localW restrictW
  rw [Equiv.arrowCongr_apply]
  simp

lemma localW_eq_iff_blockEquiv
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (ω : rt.Sample U) (f : ↥(rt.Rset Uset) → U) :
    rt.localW Uset ω = f ↔
      (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) ω.2 (Sum.inl ⟨Uset, hU⟩) =
        rt.rootBlockFunEquiv (U := U) Uset f := by
  classical
  constructor
  · intro h
    simpa [h] using rt.blockEquiv_inl_eq_rootBlockFunEquiv_localW D hU ω
  · intro h
    apply (rt.rootBlockFunEquiv (U := U) Uset).injective
    rw [← rt.blockEquiv_inl_eq_rootBlockFunEquiv_localW D hU ω]
    exact h

lemma eventW_eq_localW
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (f : ↥(rt.Rset Uset) → U) :
    rt.eventW D hU f =
      Finset.univ.filter (fun ω : rt.Sample U => rt.localW Uset ω = f) := by
  classical
  ext ω
  unfold eventW
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (rt.localW_eq_iff_blockEquiv D hU ω f).symm

noncomputable def boundaryRecord (Uset : Finset V) (yI : ↥rt.I) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) : ↥(rt.Bset Uset) → U :=
  fun x => if h : x.1 = yI.1 then b
    else z ⟨x.1, by
      rw [Finset.mem_sdiff]
      exact ⟨x.2, by simpa using h⟩⟩

lemma boundaryRecord_apply_eq (Uset : Finset V) (yI : ↥rt.I) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (x : ↥(rt.Bset Uset))
    (h : x.1 = yI.1) :
    rt.boundaryRecord Uset yI b z x = b := by
  unfold boundaryRecord
  exact dite_eq_left h

lemma boundaryRecord_apply_ne (Uset : Finset V) (yI : ↥rt.I) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (x : ↥(rt.Bset Uset))
    (h : x.1 ≠ yI.1) :
    rt.boundaryRecord Uset yI b z x =
      z ⟨x.1, by
        rw [Finset.mem_sdiff]
        exact ⟨x.2, by simpa using h⟩⟩ := by
  unfold boundaryRecord
  exact dite_eq_right h

lemma localB_eq_boundaryRecord_iff
    {Uset : Finset V} (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (ω : rt.Sample U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    rt.localB Uset ω = rt.boundaryRecord Uset yI b z ↔
      rt.zOnB Uset yI.1 ω.1 = z ∧ ω.1 yI = b := by
  classical
  constructor
  · intro h
    constructor
    · funext x
      let xB : ↥(rt.Bset Uset) := ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
      have hxne : x.1 ≠ yI.1 := by
        intro hx
        exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_singleton.mpr hx)
      have hxval := congrFun h xB
      let xz : ↥(rt.Bset Uset \ {yI.1}) := ⟨x.1, by
        rw [Finset.mem_sdiff]
        exact ⟨(Finset.mem_sdiff.mp x.2).1, by simpa using hxne⟩⟩
      have hRHS : rt.boundaryRecord Uset yI b z xB = z xz := by
        exact rt.boundaryRecord_apply_ne Uset yI b z xB hxne
      rw [hRHS] at hxval
      have hlink : rt.zOnB Uset yI.1 ω.1 x = rt.localB Uset ω xB := by
        unfold zOnB localB restrictB
        congr 1
      rw [hlink]
      exact hxval
    · let yB : ↥(rt.Bset Uset) := ⟨yI.1, hyB⟩
      have hyval := congrFun h yB
      have hRHS : rt.boundaryRecord Uset yI b z yB = b :=
        rt.boundaryRecord_apply_eq Uset yI b z yB rfl
      rw [hRHS] at hyval
      have hlink : rt.localB Uset ω yB = ω.1 yI := by
        unfold localB restrictB
        congr 1
      rw [hlink] at hyval
      exact hyval
  · intro h
    funext x
    by_cases hxy : x.1 = yI.1
    · have hRHS : rt.boundaryRecord Uset yI b z x = b :=
        rt.boundaryRecord_apply_eq Uset yI b z x hxy
      have hlhs : rt.localB Uset ω x = b := by
        have hlink : rt.localB Uset ω x = ω.1 yI := by
          unfold localB restrictB
          have hx_eq : (⟨x.1, rt.Bset_subset_I Uset x.2⟩ : ↥rt.I) = yI :=
            Subtype.ext hxy
          rw [hx_eq]
        rw [hlink, h.2]
      rw [hlhs, hRHS]
    · let xz : ↥(rt.Bset Uset \ {yI.1}) := ⟨x.1, by
        rw [Finset.mem_sdiff]
        exact ⟨x.2, by simpa using hxy⟩⟩
      have hRHS : rt.boundaryRecord Uset yI b z x = z xz :=
        rt.boundaryRecord_apply_ne Uset yI b z x hxy
      have hz_eq := congrFun h.1 xz
      have hlhs : rt.localB Uset ω x = z xz := by
        have hlink : rt.localB Uset ω x = rt.zOnB Uset yI.1 ω.1 xz := by
          unfold localB restrictB zOnB
          congr 1
        rw [hlink, hz_eq]
      rw [hlhs, hRHS]

lemma localEvent_boundaryRecord
    (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    rt.localEvent hU f (rt.boundaryRecord Uset yI b z) =
      rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z ∩ rt.eventXy yI b := by
  classical
  apply Finset.ext
  intro ω
  constructor
  · intro h
    have h' := h
    unfold localEvent at h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
    obtain ⟨hWf, hB⟩ := h'
    obtain ⟨hz, hb⟩ := (rt.localB_eq_boundaryRecord_iff yI hyB ω b z).mp hB
    have hZmem : ω ∈ rt.eventZ Uset yI.1 z := by
      unfold eventZ
      simp [hz]
    have hXymem : ω ∈ rt.eventXy yI b := by
      unfold eventXy
      simp [hb]
    simp only [Finset.mem_inter]
    refine ⟨⟨?_, hZmem⟩, hXymem⟩
    rw [rt.eventW_eq_localW]
    simp [hWf]
  · intro h
    have h' := h
    simp only [Finset.mem_inter] at h'
    obtain ⟨⟨hWmem, hZmem⟩, hXymem⟩ := h'
    have hWf : rt.localW Uset ω = f := by
      rw [rt.eventW_eq_localW] at hWmem
      simpa using hWmem
    have hZ : rt.zOnB Uset yI.1 ω.1 = z := by
      unfold eventZ at hZmem
      simpa using hZmem
    have hXy : ω.1 yI = b := by
      unfold eventXy at hXymem
      simpa using hXymem
    have hB : rt.localB Uset ω = rt.boundaryRecord Uset yI b z :=
      (rt.localB_eq_boundaryRecord_iff yI hyB ω b z).mpr ⟨hZ, hXy⟩
    unfold localEvent
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hWf, hB⟩

lemma phaseLaw_prob_eventXy
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (yI : ↥rt.I) (b : U) :
    (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventXy yI b) =
      if B.colour b = rt.colour yI.1 then
        (deg B.G b : ℝ) / (ecard B.G : ℝ) else 0 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let S : Finset (↥rt.I → U) := Finset.univ.filter (fun x => x yI = b)
  change p.prob (Finset.univ.filter (fun ω : rt.Sample U => ω.1 yI = b)) = _
  have hpre : (Finset.univ.filter (fun ω : rt.Sample U => ω.1 yI = b)) =
      Finset.univ.filter (fun ω : rt.Sample U => ω.1 ∈ S) := by
    ext ω
    simp [S]
  rw [hpre]
  have hmap : p.map Prod.fst = rt.innerLaw B hpos hE := by
    apply FinProb.ext
    intro x
    unfold p innerPhaseLaw
    exact rt.phaseLaw_map_fst_mass B hpos D K (rt.innerLaw B hpos hE) x
  have hprob : p.prob (Finset.univ.filter (fun ω : rt.Sample U => ω.1 ∈ S)) =
      (p.map Prod.fst).prob S :=
    (FinProb.prob_map p Prod.fst S).symm
  rw [hprob, hmap]
  change (treeHomLaw (rt.G.induce (↑rt.I : Set V)) rt.isTree_induce_I
      (fun x : ↥rt.I => rt.colour x.1)
      (by intro u v huv; exact rt.colour_proper huv) B hpos hE).prob S = _
  exact treeHomLaw_root_marginal (rt.G.induce (↑rt.I : Set V)) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro u v huv; exact rt.colour_proper huv) B hpos hE yI b

/-- The oriented edge `(X_u, X_y)` is uniform among the oriented host edges. -/
lemma phaseLaw_prob_eventXuXy
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (uI yI : ↥rt.I) (huy : rt.G.Adj uI.1 yI.1) (a b : U) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.eventXu uI a ∩ rt.eventXy yI b) =
      if B.G.Adj a b ∧ B.colour a = rt.colour uI.1 ∧
          B.colour b = rt.colour yI.1 then
        1 / (ecard B.G : ℝ) else 0 := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let S : Finset (↥rt.I → U) :=
    Finset.univ.filter (fun x : ↥rt.I → U => x uI = a ∧ x yI = b)
  have hpre : (rt.eventXu uI a ∩ rt.eventXy yI b) =
      Finset.univ.filter (fun ω : rt.Sample U => ω.1 ∈ S) := by
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    change (ω ∈ (Finset.univ : Finset (rt.Sample U)).filter
          (fun ω : rt.Sample U => ω.1 uI = a) ∧
        ω ∈ (Finset.univ : Finset (rt.Sample U)).filter
          (fun ω : rt.Sample U => ω.1 yI = b)) ↔ ω.1 ∈ S
    simp [S]
  rw [hpre]
  have hmap : p.map Prod.fst = rt.innerLaw B hpos hE := by
    apply FinProb.ext
    intro x
    unfold p innerPhaseLaw
    exact rt.phaseLaw_map_fst_mass B hpos D K (rt.innerLaw B hpos hE) x
  have hprob : p.prob (Finset.univ.filter (fun ω : rt.Sample U => ω.1 ∈ S)) =
      (p.map Prod.fst).prob S :=
    (FinProb.prob_map p Prod.fst S).symm
  rw [hprob, hmap]
  change (treeHomLaw (rt.G.induce (↑rt.I : Set V)) rt.isTree_induce_I
      (fun x : ↥rt.I => rt.colour x.1)
      (by intro u v huv; exact rt.colour_proper huv) B hpos hE).prob S = _
  have huy' : (rt.G.induce (↑rt.I : Set V)).Adj uI yI := huy
  exact treeHomLaw_edge_pair_mass (rt.G.induce (↑rt.I : Set V)) rt.isTree_induce_I
    (fun x : ↥rt.I => rt.colour x.1)
    (by intro u v huv; exact rt.colour_proper huv) B hpos hE huy' a b

end LeafRootedTree

end LeafCondition
