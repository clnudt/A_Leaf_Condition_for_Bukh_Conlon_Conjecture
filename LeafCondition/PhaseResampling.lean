import LeafCondition.PhaseConditional
import LeafCondition.PhaseGeometry
import LeafCondition.PhaseDefs
import LeafCondition.HostNu
import LeafCondition.ResamplingAlgebra
import Mathlib

/-!
# Resampling kernels

The posterior atom bounds, the eligible set and the two comparison kernels.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

abbrev PhaseWeights (U : Type*) :=
  (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) → (↥(rt.Bset J) → U) → ℝ

/-- The local weight of component `Uset` evaluated on a phase sample. -/
noncomputable abbrev localWeight (h : rt.PhaseWeights U) {D Uset : Finset V}
    (hU : Uset ∈ rt.components D) (ω : rt.Sample U) : ℝ :=
  h Uset (rt.localX hU ω) (rt.localW Uset ω) (rt.localB Uset ω)

lemma localX_u_eq {D Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (ω : rt.Sample U) :
    rt.localX hU ω ⟨uI.1, huU⟩ = ω.1 uI := by
  unfold localX restrictX
  congr 1

/-- The accepted posterior `\widehat\pi_{f,z,b}(a)`. -/
noncomputable def hatPi
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U) : ℝ :=
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  p.condExpect E (fun ω =>
      rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0)) /
    p.condExpect E (rt.localWeight h hU)

/-- The eligible set `\Gamma_{f,b}`. -/
noncomputable abbrev Gamma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (f : ↥(rt.Rset Uset) → U) (b : U) :
    Finset (↥(rt.Bset Uset \ {yI.1}) → U) :=
  Finset.univ.filter (fun z =>
    0 < (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.localEvent hU f (rt.boundaryRecord Uset yI b z)) ∧
      τ ≤ rt.phaseMean B hpos hE D K h hU f
        (rt.boundaryRecord Uset yI b z))

/-- The resampling subprobability kernel `Q`. -/
noncomputable def Q
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U) : ℝ :=
  if z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
    rt.condZ_WX B hpos hE D K hU yI f b z *
      rt.hatPi B hpos hE D K h hU uI yI hyB f b z a1 *
      rt.hatPi B hpos hE D K h hU uI yI hyB f b z a2
  else 0

/-- The reference probability kernel `Q₀`. -/
noncomputable def Q0
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U) : ℝ :=
  rt.condZ_W B hpos hE D K hU yI f z *
    rt.pi B hpos hE D K hU uI yI f z a1 *
    rt.pi B hpos hE D K hU uI yI f z a2

lemma hatPi_le_condProb
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) (a : U) :
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a ≤
      (1 / τ) * condProb (rt.innerPhaseLaw B hpos hE D K)
        (rt.localEvent hU f (rt.boundaryRecord Uset yI b z))
        (rt.eventXu uI a) := by
  classical
  have hτ : 0 < τ := hphase.1
  have hSupport : rt.phaseSupport B D h := hphase.2.2.2.1
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, hmean⟩ := hz'
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  have hden : τ ≤ p.condExpect E (rt.localWeight h hU) := by
    change τ ≤ rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z)
    exact hmean
  have hcond : p.condExpect E (fun ω => if ω.1 uI = a then (1 : ℝ) else 0) =
      condProb p E (rt.eventXu uI a) := by
    have hfun : (fun ω : rt.Sample U => if ω.1 uI = a then (1 : ℝ) else 0) =
        (fun ω : rt.Sample U => if ω ∈ rt.eventXu uI a then 1 else 0) := by
      funext ω
      unfold eventXu
      simp
    rw [hfun]
    exact condExpect_indicator p E (rt.eventXu uI a)
  have hnum_le :
      p.condExpect E (fun ω =>
          rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0)) ≤
        p.condExpect E (fun ω => if ω.1 uI = a then 1 else 0) := by
    refine condExpect_mono p E fun ω => ?_
    have hsup := hSupport Uset hU (rt.localX hU ω) (rt.localW Uset ω) (rt.localB Uset ω)
    by_cases hxa : ω.1 uI = a
    · have hle1 : rt.localWeight h hU ω ≤ 1 := by
        exact hsup.2.1
      simp [hxa, hle1]
    · simp [hxa]
  have hdenpos : 0 < p.condExpect E (rt.localWeight h hU) :=
    lt_of_lt_of_le hτ hden
  unfold hatPi
  let num : ℝ := p.condExpect E (fun ω =>
    rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0))
  let den : ℝ := p.condExpect E (rt.localWeight h hU)
  change num / den ≤ (1 / τ) * condProb p E (rt.eventXu uI a)
  have hnum_le_cond : num ≤ condProb p E (rt.eventXu uI a) := by
    rw [← hcond]
    exact hnum_le
  have hstep1 : num / den ≤ condProb p E (rt.eventXu uI a) / den :=
    div_le_div_of_nonneg_right hnum_le_cond (le_of_lt hdenpos)
  have hcond_nonneg : 0 ≤ condProb p E (rt.eventXu uI a) :=
    condProb_nonneg p E (rt.eventXu uI a)
  have hstep2 : condProb p E (rt.eventXu uI a) / den ≤
      (1 / τ) * condProb p E (rt.eventXu uI a) := by
    calc
      condProb p E (rt.eventXu uI a) / den =
          condProb p E (rt.eventXu uI a) * (1 / den) := by ring
      _ ≤ condProb p E (rt.eventXu uI a) * (1 / τ) := by
        refine mul_le_mul_of_nonneg_left ?_ hcond_nonneg
        exact one_div_le_one_div_of_le hτ hden
      _ = (1 / τ) * condProb p E (rt.eventXu uI a) := by ring
  exact le_trans hstep1 hstep2

lemma condProb_Xu_given_WZXy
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
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U)
    (hposE : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z))) :
    condProb (rt.innerPhaseLaw B hpos hE D K)
        (rt.localEvent hU f (rt.boundaryRecord Uset yI b z))
        (rt.eventXu uI a) =
      (rt.pi B hpos hE D K hU uI yI f z a *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0)) /
        rt.theta B hpos hE D K hU yI f z b := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let Aev := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  let Xy := rt.eventXy yI b
  let Xu := rt.eventXu uI a
  have hEeq : E = Aev ∩ Xy := by
    dsimp [E, Aev, Xy]
    exact rt.localEvent_boundaryRecord D hU yI hyB f b z
  have hsub : E ⊆ Aev := by
    rw [hEeq]
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  have hApos : 0 < p.prob Aev :=
    lt_of_lt_of_le hposE (p.prob_mono hsub)
  have htheta_eq : condProb p Aev Xy = rt.theta B hpos hE D K hU yI f z b := by
    rfl
  have htheta_pos : 0 < rt.theta B hpos hE D K hU yI f z b := by
    rw [← htheta_eq]
    unfold condProb
    refine div_pos ?_ hApos
    have hnum : 0 < p.prob (Aev ∩ Xy) := by
      rwa [← hEeq]
    exact hnum
  have hpi_eq : condProb p Aev Xu = rt.pi B hpos hE D K hU uI yI f z a := by
    rfl
  have hchain := condProb_inter p Aev Xy Xu
  rw [Finset.inter_comm Xy Xu] at hchain
  rw [← hEeq] at hchain
  have hInter := rt.condProb_interface B hpos hE D K hU uI yI huU hyB huy
    A huA hyA hH1 hH2 hnoCross hUA hBA f z a b
  have hEq : rt.theta B hpos hE D K hU yI f z b *
        condProb p E Xu =
      rt.pi B hpos hE D K hU uI yI f z a *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) := by
    rw [← htheta_eq, ← hpi_eq, ← hchain]
    exact hInter
  have htheta_ne : rt.theta B hpos hE D K hU yI f z b ≠ 0 := ne_of_gt htheta_pos
  rw [eq_div_iff htheta_ne]
  rw [mul_comm]
  exact hEq

lemma theta_pos_of_mem_Gamma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    0 < rt.theta B hpos hE D K hU yI f z b := by
  classical
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, _⟩ := hz'
  let p := rt.innerPhaseLaw B hpos hE D K
  let Aev := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  let Xy := rt.eventXy yI b
  have hEeq : E = Aev ∩ Xy := by
    dsimp [E, Aev, Xy]
    exact rt.localEvent_boundaryRecord D hU yI hyB f b z
  have hsub : E ⊆ Aev := by
    rw [hEeq]
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  have hApos : 0 < p.prob Aev :=
    lt_of_lt_of_le hEpos (p.prob_mono hsub)
  have htheta_eq : condProb p Aev Xy =
      rt.theta B hpos hE D K hU yI f z b := by
    rfl
  rw [← htheta_eq]
  unfold condProb
  refine div_pos ?_ hApos
  have hnum : 0 < p.prob (Aev ∩ Xy) := by
    rwa [← hEeq]
  exact hnum

lemma hatPi_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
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
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a ≤
      (rt.pi B hpos hE D K hU uI yI f z a *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0)) /
        (τ * rt.theta B hpos hE D K hU yI f z b) := by
  classical
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, _⟩ := hz'
  have hτ : 0 < τ := hphase.1
  have h1 := rt.hatPi_le_condProb B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB f b z hz a
  have h2 := rt.condProb_Xu_given_WZXy B hpos hE D K hU uI yI huU hyB huy
    A huA hyA hH1 hH2 hnoCross hUA hBA f b z a hEpos
  have htheta := rt.theta_pos_of_mem_Gamma B hpos hE D K h hU yI hyB τ f b z hz
  calc
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a ≤
        (1 / τ) * condProb (rt.innerPhaseLaw B hpos hE D K)
          (rt.localEvent hU f (rt.boundaryRecord Uset yI b z))
          (rt.eventXu uI a) := h1
    _ = (1 / τ) *
          ((rt.pi B hpos hE D K hU uI yI f z a *
            (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0)) /
            rt.theta B hpos hE D K hU yI f z b) := by rw [h2]
    _ = (rt.pi B hpos hE D K hU uI yI f z a *
          (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0)) /
          (τ * rt.theta B hpos hE D K hU yI f z b) := by
        field_simp [ne_of_gt hτ, ne_of_gt htheta]

lemma hatPi_atom_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a ≤ δ / τ := by
  classical
  have hτ : 0 < τ := hphase.1
  have hδ : 0 ≤ δ := hphase.2.2.1
  have hAtom : rt.phaseAtomBound B hpos hE D K h δ := hphase.2.2.2.2.1
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, hmean⟩ := hz'
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  let v : ↥Uset := ⟨uI.1, huU⟩
  have hden : τ ≤ p.condExpect E (rt.localWeight h hU) := by
    change τ ≤ rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z)
    exact hmean
  have hbound := hAtom Uset hU f (rt.boundaryRecord Uset yI b z) hEpos v a
  have hfin : (fun ω : rt.Sample U =>
        rt.localWeight h hU ω *
          (if rt.localX hU ω v = a then 1 else 0)) =
      (fun ω : rt.Sample U =>
        rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0)) := by
    funext ω
    rw [rt.localX_u_eq hU uI huU ω]
  rw [hfin] at hbound
  unfold hatPi
  let num : ℝ := p.condExpect E (fun ω =>
    rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0))
  let den : ℝ := p.condExpect E (rt.localWeight h hU)
  change num / den ≤ δ / τ
  have hdenpos : 0 < den := lt_of_lt_of_le hτ hden
  have hstep1 : num / den ≤ δ / den :=
    div_le_div_of_nonneg_right hbound (le_of_lt hdenpos)
  have hstep2 : δ / den ≤ δ / τ := by
    have hone : 1 / den ≤ 1 / τ := one_div_le_one_div_of_le hτ hden
    calc
      δ / den = δ * (1 / den) := by ring
      _ ≤ δ * (1 / τ) := mul_le_mul_of_nonneg_left hone hδ
      _ = δ / τ := by ring
  exact le_trans hstep1 hstep2

lemma sigma_pos_of_event_pos
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b)) :
    0 < rt.sigma B hpos hE D K hU yI f b := by
  classical
  unfold sigma condProb
  refine div_pos hF ?_
  have hsub : rt.eventW D hU f ∩ rt.eventXy yI b ⊆ rt.eventW D hU f := by
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  exact lt_of_lt_of_le hF ((rt.innerPhaseLaw B hpos hE D K).prob_mono hsub)

lemma condZ_WX_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hsigma : 0 < rt.sigma B hpos hE D K hU yI f b) :
    rt.condZ_WX B hpos hE D K hU yI f b z =
      (rt.condZ_W B hpos hE D K hU yI f z *
        rt.theta B hpos hE D K hU yI f z b) /
        rt.sigma B hpos hE D K hU yI f b := by
  classical
  rw [eq_div_iff (ne_of_gt hsigma)]
  rw [mul_comm]
  exact rt.sigma_mul_condZ_WX B hpos hE D K hU yI f b z

lemma hatPi_le_noind
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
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
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    rt.hatPi B hpos hE D K h hU uI yI hyB f b z a ≤
      rt.pi B hpos hE D K hU uI yI f z a /
        (τ * rt.theta B hpos hE D K hU yI f z b *
          (deg B.G a : ℝ)) := by
  classical
  have hτ : 0 < τ := hphase.1
  have htheta := rt.theta_pos_of_mem_Gamma B hpos hE D K h hU yI hyB τ f b z hz
  have hdeg : 0 < (deg B.G a : ℝ) := by
    exact_mod_cast hpos a
  have h1 := rt.hatPi_le B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA f b z a hz
  have hpi_nonneg : 0 ≤ rt.pi B hpos hE D K hU uI yI f z a :=
    condProb_nonneg (rt.innerPhaseLaw B hpos hE D K)
      (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z) (rt.eventXu uI a)
  have hq_le : (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) ≤
      1 / (deg B.G a : ℝ) := by
    by_cases hAdj : B.G.Adj a b <;> simp [hAdj]
  have hprod : rt.pi B hpos hE D K hU uI yI f z a *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) ≤
      rt.pi B hpos hE D K hU uI yI f z a * (1 / (deg B.G a : ℝ)) :=
    mul_le_mul_of_nonneg_left hq_le hpi_nonneg
  have hden_nonneg : 0 ≤ τ * rt.theta B hpos hE D K hU yI f z b :=
    le_of_lt (mul_pos hτ htheta)
  have h2 : (rt.pi B hpos hE D K hU uI yI f z a *
          (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0)) /
        (τ * rt.theta B hpos hE D K hU yI f z b) ≤
      (rt.pi B hpos hE D K hU uI yI f z a *
          (1 / (deg B.G a : ℝ))) /
        (τ * rt.theta B hpos hE D K hU yI f z b) :=
    div_le_div_of_nonneg_right hprod hden_nonneg
  have h3 : (rt.pi B hpos hE D K hU uI yI f z a *
          (1 / (deg B.G a : ℝ))) /
        (τ * rt.theta B hpos hE D K hU yI f z b) =
      rt.pi B hpos hE D K hU uI yI f z a /
        (τ * rt.theta B hpos hE D K hU yI f z b *
          (deg B.G a : ℝ)) := by
    field_simp [ne_of_gt hτ, ne_of_gt htheta, ne_of_gt hdeg]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

lemma hatPi_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a : U) :
    0 ≤ rt.hatPi B hpos hE D K h hU uI yI hyB f b z a := by
  classical
  have hSupport : rt.phaseSupport B D h := hphase.2.2.2.1
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  unfold hatPi
  refine div_nonneg ?_ ?_
  · refine condExpect_nonneg p E ?_
    intro ω
    have h0 : 0 ≤ rt.localWeight h hU ω :=
      (hSupport Uset hU (rt.localX hU ω) (rt.localW Uset ω) (rt.localB Uset ω)).1
    by_cases hxa : ω.1 uI = a <;> simp [hxa, h0]
  · refine condExpect_nonneg p E ?_
    intro ω
    exact (hSupport Uset hU (rt.localX hU ω) (rt.localW Uset ω) (rt.localB Uset ω)).1

lemma Q0_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U) :
    0 ≤ rt.Q0 B hpos hE D K hU uI yI f z a1 a2 := by
  classical
  unfold Q0
  have h1 := rt.condZ_W_nonneg B hpos hE D K hU yI f z
  have h2 := rt.pi_nonneg B hpos hE D K hU uI yI f z a1
  have h3 := rt.pi_nonneg B hpos hE D K hU uI yI f z a2
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma Q_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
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
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 ≤
      (κ ^ 2 * rt.Q0 B hpos hE D K hU uI yI f z a1 a2) /
        (τ ^ 2 * B.avgDegree ^ 2 * rt.sigma B hpos hE D K hU yI f b *
          rt.theta B hpos hE D K hU yI f z b) := by
  classical
  have hτ : 0 < τ := hphase.1
  have hsigma : 0 < rt.sigma B hpos hE D K hU yI f b :=
    rt.sigma_pos_of_event_pos B hpos hE D K hU yI f b hF
  have htheta : 0 < rt.theta B hpos hE D K hU yI f z b :=
    rt.theta_pos_of_mem_Gamma B hpos hE D K h hU yI hyB τ f b z hz
  let q1 : ℝ := if B.G.Adj a1 b then 1 / (deg B.G a1 : ℝ) else 0
  let q2 : ℝ := if B.G.Adj a2 b then 1 / (deg B.G a2 : ℝ) else 0
  let pi1 : ℝ := rt.pi B hpos hE D K hU uI yI f z a1
  let pi2 : ℝ := rt.pi B hpos hE D K hU uI yI f z a2
  let cw : ℝ := rt.condZ_W B hpos hE D K hU yI f z
  let theta : ℝ := rt.theta B hpos hE D K hU yI f z b
  let sigma : ℝ := rt.sigma B hpos hE D K hU yI f b
  let hat1 : ℝ := rt.hatPi B hpos hE D K h hU uI yI hyB f b z a1
  let hat2 : ℝ := rt.hatPi B hpos hE D K h hU uI yI hyB f b z a2
  have hQeq : rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 =
      (cw * theta / sigma) * hat1 * hat2 := by
    unfold Q
    rw [if_pos hz]
    rw [rt.condZ_WX_eq B hpos hE D K hU yI f b z hsigma]
  have h1 : hat1 ≤ (pi1 * q1) / (τ * theta) := by
    change rt.hatPi B hpos hE D K h hU uI yI hyB f b z a1 ≤
      (rt.pi B hpos hE D K hU uI yI f z a1 *
        (if B.G.Adj a1 b then 1 / (deg B.G a1 : ℝ) else 0)) /
        (τ * rt.theta B hpos hE D K hU yI f z b)
    exact rt.hatPi_le B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA f b z a1 hz
  have h2 : hat2 ≤ (pi2 * q2) / (τ * theta) := by
    change rt.hatPi B hpos hE D K h hU uI yI hyB f b z a2 ≤
      (rt.pi B hpos hE D K hU uI yI f z a2 *
        (if B.G.Adj a2 b then 1 / (deg B.G a2 : ℝ) else 0)) /
        (τ * rt.theta B hpos hE D K hU yI f z b)
    exact rt.hatPi_le B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA f b z a2 hz
  have hat1_nonneg : 0 ≤ hat1 := by
    change 0 ≤ rt.hatPi B hpos hE D K h hU uI yI hyB f b z a1
    exact rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB f b z a1
  have hat2_nonneg : 0 ≤ hat2 := by
    change 0 ≤ rt.hatPi B hpos hE D K h hU uI yI hyB f b z a2
    exact rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB f b z a2
  have pi1_nonneg : 0 ≤ pi1 := by
    change 0 ≤ rt.pi B hpos hE D K hU uI yI f z a1
    exact rt.pi_nonneg B hpos hE D K hU uI yI f z a1
  have pi2_nonneg : 0 ≤ pi2 := by
    change 0 ≤ rt.pi B hpos hE D K hU uI yI f z a2
    exact rt.pi_nonneg B hpos hE D K hU uI yI f z a2
  have q1_nonneg : 0 ≤ q1 := by
    dsimp [q1]
    by_cases hAdj : B.G.Adj a1 b
    · rw [if_pos hAdj]
      exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · rw [if_neg hAdj]
  have q2_nonneg : 0 ≤ q2 := by
    dsimp [q2]
    by_cases hAdj : B.G.Adj a2 b
    · rw [if_pos hAdj]
      exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · rw [if_neg hAdj]
  have hτθ_pos : 0 < τ * theta := mul_pos hτ htheta
  have C1_nonneg : 0 ≤ (pi1 * q1) / (τ * theta) :=
    div_nonneg (mul_nonneg pi1_nonneg q1_nonneg) (le_of_lt hτθ_pos)
  have C2_nonneg : 0 ≤ (pi2 * q2) / (τ * theta) :=
    div_nonneg (mul_nonneg pi2_nonneg q2_nonneg) (le_of_lt hτθ_pos)
  have hprod_le : hat1 * hat2 ≤
      ((pi1 * q1) / (τ * theta)) * ((pi2 * q2) / (τ * theta)) :=
    mul_le_mul h1 h2 hat2_nonneg C1_nonneg
  have hcw_nonneg : 0 ≤ cw := by
    change 0 ≤ rt.condZ_W B hpos hE D K hU yI f z
    exact rt.condZ_W_nonneg B hpos hE D K hU yI f z
  have hA'_nonneg : 0 ≤ cw * theta / sigma :=
    div_nonneg (mul_nonneg hcw_nonneg (le_of_lt htheta)) (le_of_lt hsigma)
  have hQ0_eq : rt.Q0 B hpos hE D K hU uI yI f z a1 a2 = cw * pi1 * pi2 := by
    rfl
  have hAlgebra :
      (cw * theta / sigma) * (((pi1 * q1) / (τ * theta)) *
        ((pi2 * q2) / (τ * theta))) =
      (cw * pi1 * pi2) * (q1 * q2) / (sigma * τ ^ 2 * theta) := by
    field_simp [ne_of_gt hsigma, ne_of_gt hτ, ne_of_gt htheta]
  have hQ0_nonneg : 0 ≤ cw * pi1 * pi2 := by
    have hcw : 0 ≤ cw := by
      change 0 ≤ rt.condZ_W B hpos hE D K hU yI f z
      exact rt.condZ_W_nonneg B hpos hE D K hU yI f z
    exact mul_nonneg (mul_nonneg hcw pi1_nonneg) pi2_nonneg
  have hden_pos : 0 < sigma * τ ^ 2 * theta := by
    have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
    exact mul_pos (mul_pos hsigma hτ2) htheta
  have hQ0_q_le : (cw * pi1 * pi2) * (q1 * q2) / (sigma * τ ^ 2 * theta) ≤
      (cw * pi1 * pi2) * ((κ / B.avgDegree) ^ 2) /
        (sigma * τ ^ 2 * theta) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    refine mul_le_mul_of_nonneg_left ?_ hQ0_nonneg
    have hq1_eq : q1 = (hostStep B hpos a1).mass b := by
      rw [hostStep_apply]
    have hq2_eq : q2 = (hostStep B hpos a2).mass b := by
      rw [hostStep_apply]
    have hq1_bound : q1 ≤ κ / B.avgDegree := by
      rw [hq1_eq]
      exact hostStep_mass_le B hpos hNr hn a1 b
    have hq2_bound : q2 ≤ κ / B.avgDegree := by
      rw [hq2_eq]
      exact hostStep_mass_le B hpos hNr hn a2 b
    have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
    have hκd_nonneg : 0 ≤ κ / B.avgDegree :=
      div_nonneg (le_of_lt hNr.1) (le_of_lt hdpos)
    have hqprod_le : q1 * q2 ≤ (κ / B.avgDegree) ^ 2 := by
      calc
        q1 * q2 ≤ (κ / B.avgDegree) * q2 :=
          mul_le_mul_of_nonneg_right hq1_bound q2_nonneg
        _ ≤ (κ / B.avgDegree) * (κ / B.avgDegree) :=
          mul_le_mul_of_nonneg_left hq2_bound hκd_nonneg
        _ = (κ / B.avgDegree) ^ 2 := by ring
    exact hqprod_le
  have hfinal_eq :
      (cw * pi1 * pi2) * ((κ / B.avgDegree) ^ 2) /
          (sigma * τ ^ 2 * theta) =
        (κ ^ 2 * rt.Q0 B hpos hE D K hU uI yI f z a1 a2) /
          (τ ^ 2 * B.avgDegree ^ 2 * sigma * theta) := by
    rw [hQ0_eq]
    have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
    field_simp [ne_of_gt hsigma, ne_of_gt hτ, ne_of_gt htheta, ne_of_gt hdpos]
  calc
    rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 =
        (cw * theta / sigma) * hat1 * hat2 := hQeq
    _ = (cw * theta / sigma) * (hat1 * hat2) := by ring
    _ ≤ (cw * theta / sigma) *
          (((pi1 * q1) / (τ * theta)) * ((pi2 * q2) / (τ * theta))) :=
        mul_le_mul_of_nonneg_left hprod_le hA'_nonneg
    _ = (cw * pi1 * pi2) * (q1 * q2) / (sigma * τ ^ 2 * theta) := hAlgebra
    _ ≤ (cw * pi1 * pi2) * ((κ / B.avgDegree) ^ 2) /
          (sigma * τ ^ 2 * theta) := hQ0_q_le
    _ = (κ ^ 2 * rt.Q0 B hpos hE D K hU uI yI f z a1 a2) /
          (τ ^ 2 * B.avgDegree ^ 2 * rt.sigma B hpos hE D K hU yI f b *
            rt.theta B hpos hE D K hU yI f z b) := by
        simpa [sigma, theta, cw, pi1, pi2] using hfinal_eq

lemma nu_eq_marginal_of_mem_Gamma
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventXy yI b) = B.nu b := by
  classical
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, _⟩ := hz'
  let p := rt.innerPhaseLaw B hpos hE D K
  let Aev := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  let Xy := rt.eventXy yI b
  have hEeq : E = Aev ∩ Xy := by
    dsimp [E, Aev, Xy]
    exact rt.localEvent_boundaryRecord D hU yI hyB f b z
  have hsub : E ⊆ Xy := by
    rw [hEeq]
    intro x hx
    exact (Finset.mem_inter.mp hx).2
  have hXypos : 0 < p.prob Xy :=
    lt_of_lt_of_le hEpos (p.prob_mono hsub)
  change (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventXy yI b) = B.nu b
  rw [rt.phaseLaw_prob_eventXy B hpos hE D K yI b]
  rw [rt.phaseLaw_prob_eventXy B hpos hE D K yI b] at hXypos
  by_cases hclass : B.colour b = rt.colour yI.1
  · rw [if_pos hclass]
    rfl
  · rw [if_neg hclass] at hXypos
    exfalso
    linarith

lemma hatPi_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    (∑ a : U, rt.hatPi B hpos hE D K h hU uI yI hyB f b z a) = 1 := by
  classical
  have hτ : 0 < τ := hphase.1
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, hmean⟩ := hz'
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  have hden : τ ≤ p.condExpect E (rt.localWeight h hU) := by
    change τ ≤ rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z)
    exact hmean
  have hdenpos : 0 < p.condExpect E (rt.localWeight h hU) :=
    lt_of_lt_of_le hτ hden
  have hsum_num : (∑ a : U, p.condExpect E
        (fun ω => rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0))) =
      p.condExpect E (rt.localWeight h hU) := by
    rw [← condExpect_eq_sum_indicator p E (rt.localWeight h hU)
      (fun ω : rt.Sample U => ω.1 uI)]
  unfold hatPi
  change (∑ a : U,
      (p.condExpect E (fun ω =>
        rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0))) /
        p.condExpect E (rt.localWeight h hU)) = 1
  rw [← Finset.sum_div, hsum_num]
  exact div_self (ne_of_gt hdenpos)

lemma hatPi_sq_sum_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b) :
    (∑ a : U, (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a) ^ 2) ≤ δ / τ := by
  classical
  have hτ : 0 < τ := hphase.1
  have hsum := rt.hatPi_sum B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB f b z hz
  calc
    (∑ a : U, (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a) ^ 2) ≤
        ∑ a : U, (δ / τ) * rt.hatPi B hpos hE D K h hU uI yI hyB f b z a := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hnn := rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB f b z a
      have hatom := rt.hatPi_atom_le B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB f b z a hz
      calc
        (rt.hatPi B hpos hE D K h hU uI yI hyB f b z a) ^ 2 =
            rt.hatPi B hpos hE D K h hU uI yI hyB f b z a *
              rt.hatPi B hpos hE D K h hU uI yI hyB f b z a := by ring
        _ ≤ (δ / τ) * rt.hatPi B hpos hE D K h hU uI yI hyB f b z a :=
          mul_le_mul_of_nonneg_right hatom hnn
    _ = (δ / τ) * (∑ a : U, rt.hatPi B hpos hE D K h hU uI yI hyB f b z a) := by
      rw [Finset.mul_sum]
    _ = δ / τ := by rw [hsum, mul_one]

lemma Q_likelihood_bound
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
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
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (z z' : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U)
    (hz' : z' ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b)
    {ε : ℝ} (hε : 0 < ε)
    (hσ : ε / (B.n : ℝ) ≤ rt.sigma B hpos hE D K hU yI f b)
    (hθle : rt.theta B hpos hE D K hU yI f z b ≤
      rt.theta B hpos hE D K hU yI f z' b) :
    (rt.theta B hpos hE D K hU yI f z b / B.nu b) *
        rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2 ≤
      (κ ^ 3 / (2 * τ ^ 2 * ε)) * (B.p⁻¹) ^ 2 *
        rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 := by
  classical
  have hτ : 0 < τ := hphase.1
  have hnu_pos : 0 < B.nu b := B.nu_pos hNr hn b
  have hθ0 : 0 ≤ rt.theta B hpos hE D K hU yI f z b :=
    rt.theta_nonneg B hpos hE D K hU yI f z b
  have hθ'pos : 0 < rt.theta B hpos hE D K hU yI f z' b :=
    rt.theta_pos_of_mem_Gamma B hpos hE D K h hU yI hyB τ f b z' hz'
  have hσpos : 0 < rt.sigma B hpos hE D K hU yI f b :=
    rt.sigma_pos_of_event_pos B hpos hE D K hU yI f b hF
  have hQ0 : 0 ≤ rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 :=
    rt.Q0_nonneg B hpos hE D K hU uI yI f z' a1 a2
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hNpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hp_pos : 0 < B.p := B.p_pos hNr hn hE
  have hκ : 0 < κ := hNr.1
  have hνbound : 2 / (κ * (B.n : ℝ)) ≤ B.nu b := B.nu_ge hNr hn b
  have hQle := rt.Q_le B hpos hE D hDI K h δ τ c0 hphase
    hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA f b hF hNr hn
    z' a1 a2 hz'
  have hratio_nonneg : 0 ≤ rt.theta B hpos hE D K hU yI f z b / B.nu b :=
    div_nonneg hθ0 (le_of_lt hnu_pos)
  have hstep : (rt.theta B hpos hE D K hU yI f z b / B.nu b) *
        rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2 ≤
      (rt.theta B hpos hE D K hU yI f z b / B.nu b) *
        (κ ^ 2 * rt.Q0 B hpos hE D K hU uI yI f z' a1 a2 /
          (τ ^ 2 * B.avgDegree ^ 2 * rt.sigma B hpos hE D K hU yI f b *
            rt.theta B hpos hE D K hU yI f z' b)) :=
    mul_le_mul_of_nonneg_left hQle hratio_nonneg
  have halg := likelihood_bound
    (rt.Q0 B hpos hE D K hU uI yI f z' a1 a2)
    (rt.theta B hpos hE D K hU yI f z b)
    (rt.theta B hpos hE D K hU yI f z' b)
    (rt.sigma B hpos hE D K hU yI f b)
    (B.nu b) B.avgDegree (B.n : ℝ) B.p τ κ ε
    hθ0 hθ'pos hθle hσpos hσ hnu_pos hνbound hQ0 hτ hdpos hNpos
    (by rfl) hp_pos hκ hε
  exact le_trans hstep halg

noncomputable def condZLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b)) :
    FinProb (↥(rt.Bset Uset \ {yI.1}) → U) :=
  let p := rt.innerPhaseLaw B hpos hE D K
  (p.cond (rt.eventW D hU f ∩ rt.eventXy yI b) hF).map
    (fun ω : rt.Sample U => rt.zOnB Uset yI.1 ω.1)

lemma condZLaw_mass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    (rt.condZLaw B hpos hE D K hU yI f b hF).mass z =
      rt.condZ_WX B hpos hE D K hU yI f b z := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let F := rt.eventW D hU f ∩ rt.eventXy yI b
  let Zfun : rt.Sample U → (↥(rt.Bset Uset \ {yI.1}) → U) :=
    fun ω => rt.zOnB Uset yI.1 ω.1
  change ((p.cond F hF).map Zfun).mass z = _
  rw [← FinProb.prob_filter_eq_map_mass]
  rw [FinProb.cond_prob p F (Finset.univ.filter (fun ω : rt.Sample U => Zfun ω = z)) hF]
  unfold condZ_WX condProb
  rfl

noncomputable def condZLawW
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (hW : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventW D hU f)) :
    FinProb (↥(rt.Bset Uset \ {yI.1}) → U) :=
  let p := rt.innerPhaseLaw B hpos hE D K
  (p.cond (rt.eventW D hU f) hW).map
    (fun ω : rt.Sample U => rt.zOnB Uset yI.1 ω.1)

lemma condZLawW_mass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U)
    (hW : 0 < (rt.innerPhaseLaw B hpos hE D K).prob (rt.eventW D hU f))
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    (rt.condZLawW B hpos hE D K hU yI f hW).mass z =
      rt.condZ_W B hpos hE D K hU yI f z := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let F := rt.eventW D hU f
  let Zfun : rt.Sample U → (↥(rt.Bset Uset \ {yI.1}) → U) :=
    fun ω => rt.zOnB Uset yI.1 ω.1
  change ((p.cond F hW).map Zfun).mass z = _
  rw [← FinProb.prob_filter_eq_map_mass]
  rw [FinProb.cond_prob p F (Finset.univ.filter (fun ω : rt.Sample U => Zfun ω = z)) hW]
  unfold condZ_W condProb
  rfl

lemma Q_nonneg
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) (a1 a2 : U) :
    0 ≤ rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
  classical
  unfold Q
  by_cases hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b
  · rw [if_pos hz]
    exact mul_nonneg
      (mul_nonneg (rt.condZ_WX_nonneg B hpos hE D K hU yI f b z)
        (rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z a1))
      (rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z a2)
  · rw [if_neg hz]

noncomputable def completeKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (τ : ℝ) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (a1 a2 : U) : ℝ :=
  (∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
      rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2) +
    (1 - (rt.condZLaw B hpos hE D K hU yI f b hF).prob
      (rt.Gamma B hpos hE D K h hU yI hyB τ f b)) *
      ((hostStep B hpos b).mass a1 * (hostStep B hpos b).mass a2)

lemma completeKernel_nonneg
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
    (a1 a2 : U) :
    0 ≤ rt.completeKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2 := by
  classical
  unfold completeKernel
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro z' _
    exact rt.Q_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z' a1 a2
  · apply mul_nonneg
    · have hprob := (rt.condZLaw B hpos hE D K hU yI f b hF).prob_le_one
        (rt.Gamma B hpos hE D K h hU yI hyB τ f b)
      linarith
    · exact mul_nonneg (FinProb.mass_nonneg (hostStep B hpos b) a1)
        (FinProb.mass_nonneg (hostStep B hpos b) a2)

lemma completeKernel_sum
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
    (∑ a1 : U, ∑ a2 : U,
      rt.completeKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2) = 1 := by
  classical
  let μ : FinProb (↥(rt.Bset Uset \ {yI.1}) → U) :=
    rt.condZLaw B hpos hE D K hU yI f b hF
  let G : Finset (↥(rt.Bset Uset \ {yI.1}) → U) :=
    rt.Gamma B hpos hE D K h hU yI hyB τ f b
  let S : ℝ := μ.prob G
  let hs : FinProb U := hostStep B hpos b
  have hQsum : ∀ z : (↥(rt.Bset Uset \ {yI.1}) → U),
      (∑ a1 : U, ∑ a2 : U, rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) =
        if z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
          rt.condZ_WX B hpos hE D K hU yI f b z else 0 := by
    intro z
    by_cases hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b
    · rw [if_pos hz]
      unfold Q
      simp only [hz, if_true]
      let c : ℝ := rt.condZ_WX B hpos hE D K hU yI f b z
      let f0 : U → ℝ := fun a => rt.hatPi B hpos hE D K h hU uI yI hyB f b z a
      have hfactor : (∑ a1 : U, ∑ a2 : U, c * f0 a1 * f0 a2) =
          c * (∑ a1 : U, f0 a1) * (∑ a2 : U, f0 a2) := by
        calc
          (∑ a1 : U, ∑ a2 : U, c * f0 a1 * f0 a2)
              = ∑ a1 : U, (c * f0 a1) * (∑ a2 : U, f0 a2) := by
                apply Finset.sum_congr rfl
                intro a1 _
                rw [Finset.mul_sum]
          _ = (∑ a1 : U, c * f0 a1) * (∑ a2 : U, f0 a2) := by
                rw [← Finset.sum_mul]
          _ = c * (∑ a1 : U, f0 a1) * (∑ a2 : U, f0 a2) := by
                congr 1
                rw [Finset.mul_sum]
      change (∑ a1 : U, ∑ a2 : U, c * f0 a1 * f0 a2) = c
      rw [hfactor]
      have hhat := rt.hatPi_sum B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z hz
      simp only [f0, hhat, mul_one]
    · rw [if_neg hz]
      unfold Q
      simp only [hz, if_false]
      simp
  have hQtotal : (∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
      ∑ a1 : U, ∑ a2 : U, rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) = S := by
    simp_rw [hQsum]
    have hif : (∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
        if z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
          rt.condZ_WX B hpos hE D K hU yI f b z else 0) =
        ∑ z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b,
          rt.condZ_WX B hpos hE D K hU yI f b z := by
      rw [← Finset.sum_filter]
      congr 1
      ext z
      simp
    rw [hif]
    simp only [S, μ]
    rw [FinProb.prob]
    apply Finset.sum_congr rfl
    intro z _
    exact (rt.condZLaw_mass B hpos hE D K hU yI f b hF z).symm
  have hQswap : (∑ a1 : U, ∑ a2 : U,
      ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
        rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) =
      ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
        ∑ a1 : U, ∑ a2 : U, rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
    calc
      (∑ a1 : U, ∑ a2 : U, ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2)
          = ∑ a2 : U, ∑ a1 : U, ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
              rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
                rw [Finset.sum_comm]
      _ = ∑ a2 : U, ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
            ∑ a1 : U, rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
                apply Finset.sum_congr rfl
                intro a2 _
                rw [Finset.sum_comm]
      _ = ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
            ∑ a2 : U, ∑ a1 : U,
              rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
                rw [Finset.sum_comm]
      _ = ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
            ∑ a1 : U, ∑ a2 : U,
              rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2 := by
                apply Finset.sum_congr rfl
                intro z _
                rw [Finset.sum_comm]
  have hfall : (∑ a1 : U, ∑ a2 : U,
        (1 - S) * (hs.mass a1 * hs.mass a2)) =
      (1 - S) * ((∑ a1 : U, hs.mass a1) * (∑ a2 : U, hs.mass a2)) := by
    calc
      (∑ a1 : U, ∑ a2 : U, (1 - S) * (hs.mass a1 * hs.mass a2))
          = ∑ a1 : U, (1 - S) * hs.mass a1 * (∑ a2 : U, hs.mass a2) := by
            apply Finset.sum_congr rfl
            intro a1 _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a2 _
            ring
      _ = (∑ a1 : U, (1 - S) * hs.mass a1) * (∑ a2 : U, hs.mass a2) := by
            rw [← Finset.sum_mul]
      _ = ((1 - S) * (∑ a1 : U, hs.mass a1)) * (∑ a2 : U, hs.mass a2) := by
            congr 1
            rw [Finset.mul_sum]
      _ = (1 - S) * ((∑ a1 : U, hs.mass a1) * (∑ a2 : U, hs.mass a2)) := by
            ring
  calc
    (∑ a1 : U, ∑ a2 : U,
      rt.completeKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2)
        = (∑ a1 : U, ∑ a2 : U, ∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) +
          (∑ a1 : U, ∑ a2 : U, (1 - S) * (hs.mass a1 * hs.mass a2)) := by
            simp only [completeKernel, hs, S, μ, G]
            simp only [Finset.sum_add_distrib]
    _ = (∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
          ∑ a1 : U, ∑ a2 : U,
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) +
        (1 - S) * ((∑ a1 : U, hs.mass a1) * (∑ a2 : U, hs.mass a2)) := by
            rw [hQswap, hfall]
    _ = S + (1 - S) * (1 * 1) := by
            rw [hQtotal, hs.sum_mass]
    _ = 1 := by ring

lemma Q_double_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    (∑ a1 : U, ∑ a2 : U, rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) =
      if z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
        rt.condZ_WX B hpos hE D K hU yI f b z else 0 := by
  classical
  by_cases hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b
  · rw [if_pos hz]
    unfold Q
    simp only [hz, if_true]
    let c : ℝ := rt.condZ_WX B hpos hE D K hU yI f b z
    let f0 : U → ℝ := fun a => rt.hatPi B hpos hE D K h hU uI yI hyB f b z a
    have hfactor : (∑ a1 : U, ∑ a2 : U, c * f0 a1 * f0 a2) =
        c * (∑ a1 : U, f0 a1) * (∑ a2 : U, f0 a2) := by
      calc
        (∑ a1 : U, ∑ a2 : U, c * f0 a1 * f0 a2)
            = ∑ a1 : U, (c * f0 a1) * (∑ a2 : U, f0 a2) := by
              apply Finset.sum_congr rfl
              intro a1 _
              rw [Finset.mul_sum]
        _ = (∑ a1 : U, c * f0 a1) * (∑ a2 : U, f0 a2) := by
              rw [← Finset.sum_mul]
        _ = c * (∑ a1 : U, f0 a1) * (∑ a2 : U, f0 a2) := by
              congr 1
              rw [Finset.mul_sum]
    change (∑ a1 : U, ∑ a2 : U, c * f0 a1 * f0 a2) = c
    rw [hfactor]
    have hhat := rt.hatPi_sum B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z hz
    simp only [f0, hhat, mul_one]
  · rw [if_neg hz]
    unfold Q
    simp only [hz, if_false]
    simp

lemma Q_total_mass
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
    (∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
        ∑ a1 : U, ∑ a2 : U, rt.Q B hpos hE D K h hU uI yI hyB τ f b z a1 a2) =
      (rt.condZLaw B hpos hE D K hU yI f b hF).prob
        (rt.Gamma B hpos hE D K h hU yI hyB τ f b) := by
  classical
  simp_rw [rt.Q_double_sum B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b]
  have hif : (∑ z : (↥(rt.Bset Uset \ {yI.1}) → U),
      if z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
        rt.condZ_WX B hpos hE D K hU yI f b z else 0) =
      ∑ z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b,
        rt.condZ_WX B hpos hE D K hU yI f b z := by
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp
  rw [hif]
  rw [FinProb.prob]
  apply Finset.sum_congr rfl
  intro z _
  exact (rt.condZLaw_mass B hpos hE D K hU yI f b hF z).symm

noncomputable def failureKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (τ : ℝ) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (a1 a2 : U) : ℝ :=
  (1 - (rt.condZLaw B hpos hE D K hU yI f b hF).prob
      (rt.Gamma B hpos hE D K h hU yI hyB τ f b)) *
    ((hostStep B hpos b).mass a1 * (hostStep B hpos b).mass a2)

lemma failureKernel_sum
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (τ : ℝ) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b)) :
    (∑ a1 : U, ∑ a2 : U,
        rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2) =
      1 - (rt.condZLaw B hpos hE D K hU yI f b hF).prob
        (rt.Gamma B hpos hE D K h hU yI hyB τ f b) := by
  classical
  let S : ℝ := (rt.condZLaw B hpos hE D K hU yI f b hF).prob
    (rt.Gamma B hpos hE D K h hU yI hyB τ f b)
  let hs : FinProb U := hostStep B hpos b
  have hfall : (∑ a1 : U, ∑ a2 : U,
        (1 - S) * (hs.mass a1 * hs.mass a2)) =
      (1 - S) * ((∑ a1 : U, hs.mass a1) * (∑ a2 : U, hs.mass a2)) := by
    calc
      (∑ a1 : U, ∑ a2 : U, (1 - S) * (hs.mass a1 * hs.mass a2))
          = ∑ a1 : U, (1 - S) * hs.mass a1 * (∑ a2 : U, hs.mass a2) := by
            apply Finset.sum_congr rfl
            intro a1 _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a2 _
            ring
      _ = (∑ a1 : U, (1 - S) * hs.mass a1) * (∑ a2 : U, hs.mass a2) := by
            rw [← Finset.sum_mul]
      _ = ((1 - S) * (∑ a1 : U, hs.mass a1)) * (∑ a2 : U, hs.mass a2) := by
            congr 1
            rw [Finset.mul_sum]
      _ = (1 - S) * ((∑ a1 : U, hs.mass a1) * (∑ a2 : U, hs.mass a2)) := by
            ring
  unfold failureKernel
  change (∑ a1 : U, ∑ a2 : U, (1 - S) * (hs.mass a1 * hs.mass a2)) = 1 - S
  rw [hfall, hs.sum_mass]
  ring

lemma completeKernel_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (τ : ℝ) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (a1 a2 : U) :
    rt.completeKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2 =
      (∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2) +
        rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2 := by
  rfl

abbrev ResampleData (U : Type*) (Uset : Finset V) (yI : ↥rt.I) : Type _ :=
  Option (↥(rt.Bset Uset \ {yI.1}) → U) × U × U

noncomputable def resamplingLaw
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
    FinProb (rt.ResampleData U Uset yI) where
  mass := fun p =>
    match p with
    | (none, a1, a2) =>
        rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2
    | (some z', a1, a2) =>
        rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2
  nonneg := by
    intro p
    rcases p with ⟨o, a1, a2⟩
    cases o with
    | none =>
        unfold failureKernel
        apply mul_nonneg
        · have hprob := (rt.condZLaw B hpos hE D K hU yI f b hF).prob_le_one
            (rt.Gamma B hpos hE D K h hU yI hyB τ f b)
          linarith
        · exact mul_nonneg (FinProb.mass_nonneg (hostStep B hpos b) a1)
            (FinProb.mass_nonneg (hostStep B hpos b) a2)
    | some z' =>
        exact rt.Q_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z' a1 a2
  sum_eq_one := by
    classical
    have hsum : (∑ p : rt.ResampleData U Uset yI,
        (match p with
         | (none, a1, a2) =>
             rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2
         | (some z', a1, a2) =>
             rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2)) =
        (∑ a1 : U, ∑ a2 : U,
            rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF a1 a2) +
          (∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
            ∑ a1 : U, ∑ a2 : U,
              rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2) := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_option]
      simp_rw [Fintype.sum_prod_type]
    rw [hsum]
    rw [rt.failureKernel_sum B hpos hE D K h hU uI yI huU hyB τ f b hF]
    rw [rt.Q_total_mass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b hF]
    ring

abbrev OtherBlockIndex (D : Finset V) (r1 r2 : ↥(rt.Rset D)) : Type _ :=
  { b : rt.BlockIndex D // b ≠ Sum.inr r1 ∧ b ≠ Sum.inr r2 }

noncomputable def otherBlockLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D)) :
    FinProb ((b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :=
  FinProb.pi (fun b => rt.blockDist B hpos D K x b.1)

abbrev ExtSample (U : Type*) (Uset : Finset V) (yI : ↥rt.I) : Type _ :=
  rt.Sample U × Option (↥(rt.Bset Uset \ {yI.1}) → U)

noncomputable def oldBlockIdx {D : Finset V} {Uset : Finset V}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D)) :
    rt.OtherBlockIndex D r1 r2 :=
  ⟨Sum.inl ⟨Uset, hU⟩, by simp, by simp⟩

noncomputable def fOf {D : Finset V} {Uset : Finset V}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    ↥(rt.Rset Uset) → U :=
  (rt.rootBlockFunEquiv (U := U) Uset).symm (g (rt.oldBlockIdx hU r1 r2))

noncomputable def bOf {Uset : Finset V} {yI : ↥rt.I}
    (hyB : yI.1 ∈ rt.Bset Uset) (x : ↥rt.I → U) : U :=
  x ⟨yI.1, rt.Bset_subset_I Uset hyB⟩

noncomputable def assemble {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI) :
    rt.ExtSample U Uset yI :=
  let a1 : U := rdata.2.1
  let a2 : U := rdata.2.2
  let o : Option (↥(rt.Bset Uset \ {yI.1}) → U) := rdata.1
  let full : (b : rt.BlockIndex D) → ↥(rt.rootBlockIndex D b) → U := fun b =>
    if h1 : b = Sum.inr r1 then
      h1.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r1)) => a1)
    else if h2 : b = Sum.inr r2 then
      h2.symm ▸ (fun _ : ↥(rt.rootBlockIndex D (Sum.inr r2)) => a2)
    else
      g ⟨b, h1, h2⟩
  let w : ↥rt.R → U :=
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
      (rt.exists_unique_rootBlock D)).symm full
  ((x, w), o)

noncomputable def defaultResamplingLaw
    (B : BipartiteHost U) (hn : 0 < B.n)
    (Uset : Finset V) (yI : ↥rt.I) :
    FinProb (rt.ResampleData U Uset yI) :=
  let a0 : U :=
    Classical.choice (Fintype.card_pos_iff.mp
      (by simpa [BipartiteHost.n] using hn))
  { mass := fun p => if p = (none, a0, a0) then 1 else 0
    nonneg := by
      intro p
      by_cases h : p = (none, a0, a0) <;> simp [h]
    sum_eq_one := by
      classical
      rw [Finset.sum_eq_single (none, a0, a0)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  }

noncomputable def extendedKernel
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U) :
    FinProb (rt.ResampleData U Uset yI) :=
  let f := rt.fOf hU r1 r2 g
  let b := rt.bOf hyB x
  if hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b) then
    rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b hF
  else
    rt.defaultResamplingLaw B hn Uset yI

noncomputable def extendedLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hn : 0 < B.n) :
    FinProb (rt.ExtSample U Uset yI) :=
  FinProb.bind (rt.innerLaw B hpos hE)
    (fun x =>
      FinProb.bind (rt.otherBlockLaw B hpos D K x r1 r2)
        (fun g =>
          FinProb.map (fun rdata => rt.assemble hU r1 r2 x g rdata)
            (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn x g)))

end LeafRootedTree

end LeafCondition
