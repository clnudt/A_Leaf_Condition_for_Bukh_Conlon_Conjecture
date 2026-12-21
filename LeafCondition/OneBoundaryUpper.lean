import LeafCondition.OneBoundarySelect
import LeafCondition.PhaseConditional
import LeafCondition.UnregisteredBound

/-!
# Probability bounds for the one-boundary argument

This file relates the registration and collision counts to probabilities under
the phase law, starting with the unregistered-edge event.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma sum_const_cast {α : Type*} (Bad : Finset α) (K : ℕ) :
    (((∑ _x ∈ Bad, (K : ℕ)) : ℕ) : ℝ) = (K : ℝ) * (Bad.card : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

lemma sum_const_nat {α : Type*} (s : Finset α) (C : ℕ) :
    (∑ _x ∈ s, C) = s.card * C := by
  simp [Finset.sum_const, nsmul_eq_mul]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma prob_eq_prob_posMass {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s : Finset α) :
    p.prob s = p.prob (s ∩ Finset.univ.filter (fun a => 0 < p.mass a)) := by
  classical
  let pos : Finset α := Finset.univ.filter (fun a => 0 < p.mass a)
  have hzero : ∀ a ∈ s, a ∉ s ∩ pos → p.mass a = 0 := by
    intro a ha hnot
    have hnotpos : ¬ 0 < p.mass a := by
      intro hp
      exact hnot (Finset.mem_inter.mpr
        ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
    exact le_antisymm (le_of_not_gt hnotpos) (p.nonneg a)
  have hsum : ∑ a ∈ s ∩ pos, p.mass a = ∑ a ∈ s, p.mass a :=
    Finset.sum_subset Finset.inter_subset_left (fun a ha hnot => hzero a ha hnot)
  unfold FinProb.prob
  exact hsum.symm

lemma prob_union_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s t : Finset α) :
    p.prob (s ∪ t) ≤ p.prob s + p.prob t := by
  classical
  have hdisj : Disjoint (s \ t) t := by
    rw [Finset.disjoint_left]
    intro x hx ht
    exact (Finset.mem_sdiff.mp hx).2 ht
  have hsum : p.prob ((s \ t) ∪ t) = p.prob (s \ t) + p.prob t :=
    FinProb.prob_union_of_disjoint p hdisj
  have hunion : s ∪ t = (s \ t) ∪ t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion, hsum]
  have hle : p.prob (s \ t) ≤ p.prob s := p.prob_mono Finset.sdiff_subset
  linarith

lemma prob_biUnion_le {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (p : FinProb α) (s : Finset β) (g : β → Finset α) :
    p.prob (s.biUnion g) ≤ ∑ b ∈ s, p.prob (g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc
      p.prob (g a ∪ s.biUnion g) ≤ p.prob (g a) + p.prob (s.biUnion g) :=
        prob_union_le p _ _
      _ ≤ p.prob (g a) + ∑ b ∈ s, p.prob (g b) := by linarith [ih]

lemma condProb_univ_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (E : Finset α) : condProb p E Finset.univ ≤ 1 := by
  unfold condProb
  have hnum : p.prob (E ∩ Finset.univ) = p.prob E := by rw [Finset.inter_univ]
  rw [hnum]
  by_cases h : p.prob E = 0
  · simp [h]
  · have hpos : 0 < p.prob E := lt_of_le_of_ne (p.prob_nonneg E) (Ne.symm h)
    exact (div_le_one hpos).mpr le_rfl

lemma eventW_mem_iff_localW (D : Finset V) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (f : ↥(rt.Rset Uset) → W) (ω : rt.Sample W) :
    ω ∈ rt.eventW D hU f ↔ rt.localW Uset ω = f := by
  rw [rt.eventW_eq_localW D hU f]
  simp

set_option maxHeartbeats 1000000 in
/-- In the one-boundary case the event `Z = z` is trivial. -/
lemma eventZ_eq_univ_of_card_one {Uset : Finset V}
    (hbound : (rt.Bset Uset).card = 1)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z : ↥(rt.Bset Uset \ {yI.1}) → W) :
    rt.eventZ Uset yI.1 z = Finset.univ := by
  classical
  have hBset : rt.Bset Uset = {yI.1} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hbound
    have hyw : yI.1 = w := by
      have hmem : yI.1 ∈ ({w} : Finset V) := by rw [← hw]; exact hyB
      exact Finset.mem_singleton.mp hmem
    rw [hw, hyw]
  have hempty : rt.Bset Uset \ {yI.1} = ∅ := by
    rw [hBset]
    simp
  ext ω
  change ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
      (fun ω : rt.Sample W => rt.zOnB Uset yI.1 ω.1 = z) ↔
    ω ∈ (Finset.univ : Finset (rt.Sample W))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hsub : Subsingleton (↥(rt.Bset Uset \ {yI.1}) → W) := by
    constructor
    intro f g
    funext x
    have hx : x.1 ∈ rt.Bset Uset \ {yI.1} := x.2
    have hxempty : x.1 ∈ (∅ : Finset V) := by
      rw [← hempty]
      exact hx
    exact (Finset.notMem_empty x.1 hxempty).elim
  exact Subsingleton.elim _ _

set_option maxHeartbeats 1000000 in
/-- The interface data for the one-boundary split, with the boundary vertex
`yI` fixed. -/
lemma exists_oneBoundaryInterface {Uset : Finset V}
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) :
    ∃ (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (A : Finset ↥rt.I),
      rt.G.Adj uI.1 yI.1 ∧ uI ∉ A ∧ yI ∈ A ∧
      ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree ∧
      ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
        ¬ (innerGraph rt).Adj a b) ∧
      (∀ z (hz : z ∈ Uset),
        (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A) ∧
      (∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
        (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A) := by
  classical
  obtain ⟨u, huU, A, huy, huA, hyA, hH1, hH2, hnoCross, hUA, hBA⟩ :=
    rt.exists_interface_data hU hyB
  let uI : ↥rt.I := ⟨u, rt.component_subset_I hU huU⟩
  have hyEq : yI = (⟨yI.1, rt.Bset_subset_I Uset hyB⟩ : ↥rt.I) := Subtype.ext rfl
  refine ⟨uI, huU, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [uI] using huy
  · exact huA
  · rw [hyEq]
    exact hyA
  · simpa [uI] using hH1
  · exact hH2
  · simpa [uI] using hnoCross
  · exact hUA
  · exact hBA

set_option maxHeartbeats 1000000 in
/-- Since the acceptance weight is at most one, the accepted mass is at most
the probability of the good event. -/
lemma oneBoundaryAcceptedMass_le_prob {Uset : Finset V} {lam : ℝ}
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W) :
    rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0 ≤
      (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let Good := rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0
  have hle : rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0 ≤
      ∑ ω ∈ Good, p.mass ω := by
    unfold oneBoundaryAcceptedMass
    change (∑ ω ∈ Good, p.mass ω * rt.localWeight h hU ω) ≤ ∑ ω ∈ Good, p.mass ω
    apply Finset.sum_le_sum
    intro ω _
    have hwt : rt.localWeight h hU ω ≤ 1 :=
      (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
        (rt.localB Uset ω)).2.1
    exact mul_le_of_le_one_right (p.nonneg ω) hwt
  calc
    rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0
        ≤ ∑ ω ∈ Good, p.mass ω := hle
    _ = p.prob Good := rfl

set_option maxHeartbeats 1000000 in
/-- Positive phase mass forces the inner map `X_I` to be a class-preserving
homomorphism. -/
lemma innerPhaseLaw_mass_pos_classHom
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    {ω : rt.Sample W}
    (hω : 0 < (rt.innerPhaseLaw B hpos hE D Kfun).mass ω) :
    IsClassHom rt.innerGraph (fun z : ↥rt.I => rt.colour z.1) B ω.1 := by
  classical
  have hmass : (rt.innerPhaseLaw B hpos hE D Kfun).mass ω =
      (rt.innerLaw B hpos hE).mass ω.1 *
        (rt.rootLaw B hpos D Kfun ω.1).mass ω.2 := by
    unfold innerPhaseLaw
    exact rt.phaseLaw_mass B hpos D Kfun (rt.innerLaw B hpos hE) ω.1 ω.2
  rw [hmass] at hω
  have hroot : 0 ≤ (rt.rootLaw B hpos D Kfun ω.1).mass ω.2 :=
    (rt.rootLaw B hpos D Kfun ω.1).nonneg ω.2
  have hinner : 0 < (rt.innerLaw B hpos hE).mass ω.1 := by
    by_contra hle
    have hzero : (rt.innerLaw B hpos hE).mass ω.1 = 0 :=
      le_antisymm (le_of_not_gt hle) ((rt.innerLaw B hpos hE).nonneg ω.1)
    rw [hzero, zero_mul] at hω
    exact lt_irrefl _ hω
  exact rt.innerLaw_mass_pos_isClassHom B hpos hE hinner

set_option maxHeartbeats 1000000 in
/-- The accepted mass is at most the probability of the positive-weight part of
the good event. -/
lemma oneBoundaryAcceptedMass_le_weightedGoodEvent {Uset : Finset V}
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W) :
    rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0 ≤
      (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0 ∩
          Finset.univ.filter (fun ω : rt.Sample W =>
            0 < rt.localWeight h hU ω)) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let Good := rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0
  let Wpos : Finset (rt.Sample W) :=
    Finset.univ.filter (fun ω : rt.Sample W => 0 < rt.localWeight h hU ω)
  have hnonneg : ∀ ω : rt.Sample W, 0 ≤ rt.localWeight h hU ω := fun ω =>
    (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω)).1
  have hle1 : ∀ ω : rt.Sample W, rt.localWeight h hU ω ≤ 1 := fun ω =>
    (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω)).2.1
  have hzero : ∀ ω ∈ Good, ω ∉ Good ∩ Wpos →
      p.mass ω * rt.localWeight h hU ω = 0 := by
    intro ω hω hnot
    have hmemW : ω ∉ Wpos := by
      intro hmem
      exact hnot (Finset.mem_inter.mpr ⟨hω, hmem⟩)
    have hnotpos : ¬ 0 < rt.localWeight h hU ω := by
      intro hposω
      exact hmemW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposω⟩)
    have hzeroω : rt.localWeight h hU ω = 0 :=
      le_antisymm (le_of_not_gt hnotpos) (hnonneg ω)
    rw [hzeroω, mul_zero]
  have hsum_eq : ∑ ω ∈ Good ∩ Wpos, p.mass ω * rt.localWeight h hU ω =
      ∑ ω ∈ Good, p.mass ω * rt.localWeight h hU ω :=
    Finset.sum_subset Finset.inter_subset_left
      (fun ω hω hnot => hzero ω hω hnot)
  have hle : ∑ ω ∈ Good ∩ Wpos, p.mass ω * rt.localWeight h hU ω ≤
      ∑ ω ∈ Good ∩ Wpos, p.mass ω := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_of_le_one_right (p.nonneg ω) (hle1 ω)
  calc
    rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0
        = ∑ ω ∈ Good, p.mass ω * rt.localWeight h hU ω := by
          unfold oneBoundaryAcceptedMass
          rfl
    _ = ∑ ω ∈ Good ∩ Wpos, p.mass ω * rt.localWeight h hU ω := hsum_eq.symm
    _ ≤ ∑ ω ∈ Good ∩ Wpos, p.mass ω := hle
    _ = p.prob (Good ∩ Wpos) := rfl

set_option maxHeartbeats 1000000 in
/-- The probability that the oriented edge `X_u X_y` is unregistered is at most
the density of unregistered oriented edges. -/
lemma phaseLaw_prob_unregistered_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (uI yI : ↥rt.I) (huy : rt.G.Adj uI.1 yI.1)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (Finset.univ.filter (fun ω : rt.Sample W =>
          (ω.1 uI, ω.1 yI) ∈
            (rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar ySt G))
      ≤ (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar ySt G).card : ℝ) /
          (ecard B.G : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let st := rt.oneBoundarySmallTree hbound hadm
  let Ureg : Finset (W × W) := st.unregisteredEdges B K rstar ySt G
  let Uevent : Finset (rt.Sample W) :=
    Finset.univ.filter (fun ω : rt.Sample W => (ω.1 uI, ω.1 yI) ∈ Ureg)
  change p.prob Uevent ≤ (Ureg.card : ℝ) / (ecard B.G : ℝ)
  have hsub : Uevent ⊆ Ureg.biUnion
      (fun q : W × W => rt.eventXu uI q.1 ∩ rt.eventXy yI q.2) := by
    intro ω hω
    have hpair : (ω.1 uI, ω.1 yI) ∈ Ureg := by
      simpa [Uevent] using hω
    refine Finset.mem_biUnion.mpr ⟨(ω.1 uI, ω.1 yI), hpair, ?_⟩
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · change ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
          (fun ω' : rt.Sample W => ω'.1 uI = (ω.1 uI, ω.1 yI).1)
      simp
    · change ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
          (fun ω' : rt.Sample W => ω'.1 yI = (ω.1 uI, ω.1 yI).2)
      simp
  calc
    p.prob Uevent ≤ p.prob (Ureg.biUnion (fun q : W × W =>
        rt.eventXu uI q.1 ∩ rt.eventXy yI q.2)) := FinProb.prob_mono p hsub
    _ ≤ ∑ q ∈ Ureg, p.prob (rt.eventXu uI q.1 ∩ rt.eventXy yI q.2) :=
      FinProb.prob_biUnion_le p Ureg
        (fun q : W × W => rt.eventXu uI q.1 ∩ rt.eventXy yI q.2)
    _ ≤ ∑ _q ∈ Ureg, (1 / (ecard B.G : ℝ)) := by
      apply Finset.sum_le_sum
      intro q _
      have h := rt.phaseLaw_prob_eventXuXy B hpos hE D Kfun uI yI huy q.1 q.2
      rw [h]
      split_ifs <;> simp
    _ = (Ureg.card : ℝ) / (ecard B.G : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

set_option maxHeartbeats 1000000 in
/-- If the number of unregistered oriented edges is at most `γ n d`, then the
probability that `X_u X_y` is unregistered is at most `2γ`. -/
lemma phaseLaw_prob_unregistered_le_of_card {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (uI yI : ↥rt.I) (huy : rt.G.Adj uI.1 yI.1)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (γ : ℝ)
    (hcard : (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar ySt G).card : ℝ)
      ≤ γ * (B.n : ℝ) * B.avgDegree) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (Finset.univ.filter (fun ω : rt.Sample W =>
          (ω.1 uI, ω.1 yI) ∈
            (rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar ySt G))
      ≤ 2 * γ := by
  classical
  let Ureg : Finset (W × W) :=
    (rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar ySt G
  have hn : 0 < B.n := n_pos_of_edgeFinset_pos B hE
  have he_pos : 0 < (ecard B.G : ℝ) := by exact_mod_cast hE
  have hnd : (B.n : ℝ) * B.avgDegree = 2 * (ecard B.G : ℝ) := by
    unfold BipartiteHost.avgDegree
    have hnne : (B.n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    field_simp [hnne]
  calc
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (Finset.univ.filter (fun ω : rt.Sample W =>
          (ω.1 uI, ω.1 yI) ∈
            (rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar ySt G))
        ≤ (Ureg.card : ℝ) / (ecard B.G : ℝ) :=
      rt.phaseLaw_prob_unregistered_le hbound hadm B hpos hE D Kfun uI yI huy G rstar ySt
    _ ≤ (γ * (B.n : ℝ) * B.avgDegree) / (ecard B.G : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt he_pos)
      simpa [Ureg] using hcard
    _ = γ * ((B.n : ℝ) * B.avgDegree) / (ecard B.G : ℝ) := by ring
    _ = γ * (2 * (ecard B.G : ℝ)) / (ecard B.G : ℝ) := by rw [hnd]
    _ = 2 * γ := by
      field_simp [ne_of_gt he_pos]

set_option maxHeartbeats 1000000 in
/-- Conditional on `X_u = a` and the interface data, the probability that
`X_y` lands in a set `S` of neighbours is at most `|S| / deg(a)` times the
conditional probability of `X_u = a`. -/
lemma condProb_eventXy_mem_le
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (f : ↥(rt.Rset Uset) → W)
    (z : ↥(rt.Bset Uset \ {yI.1}) → W)
    (a : W) (S : Finset W) (hS : ∀ b ∈ S, B.G.Adj a b) :
    condProb (rt.innerPhaseLaw B hpos hE D Kfun)
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (rt.eventXu uI a ∩ Finset.univ.filter
          (fun ω : rt.Sample W => ω.1 yI ∈ S)) ≤
      (S.card : ℝ) / (deg B.G a : ℝ) *
        condProb (rt.innerPhaseLaw B hpos hE D Kfun)
          (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z) (rt.eventXu uI a) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let E := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let Xu := rt.eventXu uI a
  let XyS : Finset (rt.Sample W) :=
    Finset.univ.filter (fun ω : rt.Sample W => ω.1 yI ∈ S)
  have hfiber := LeafCondition.condProb_eq_sum_condProb_fiber p E (Xu ∩ XyS)
    (fun ω : rt.Sample W => ω.1 yI)
  have hterm : ∀ b : W,
      condProb p E ((Xu ∩ XyS) ∩ rt.eventXy yI b) =
        if b ∈ S then condProb p E (Xu ∩ rt.eventXy yI b) else 0 := by
    intro b
    by_cases hb : b ∈ S
    · rw [if_pos hb]
      congr 1
      ext ω
      simp only [Finset.mem_inter]
      change ((ω ∈ rt.eventXu uI a) ∧
          (ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
            (fun ω' : rt.Sample W => ω'.1 yI ∈ S))) ∧
          (ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
            (fun ω' : rt.Sample W => ω'.1 yI = b)) ↔
        (ω ∈ rt.eventXu uI a) ∧
          (ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
            (fun ω' : rt.Sample W => ω'.1 yI = b))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx, _⟩, hb'⟩
        exact ⟨hx, hb'⟩
      · rintro ⟨hx, hb'⟩
        refine ⟨⟨hx, ?_⟩, hb'⟩
        rw [hb']
        exact hb
    · rw [if_neg hb]
      have hempty : (Xu ∩ XyS) ∩ rt.eventXy yI b = ∅ := by
        ext ω
        simp only [Finset.mem_inter]
        change ((ω ∈ rt.eventXu uI a) ∧
            (ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
              (fun ω' : rt.Sample W => ω'.1 yI ∈ S))) ∧
            (ω ∈ (Finset.univ : Finset (rt.Sample W)).filter
              (fun ω' : rt.Sample W => ω'.1 yI = b)) ↔
          ω ∈ (∅ : Finset (rt.Sample W))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hx, hS⟩, hb'⟩
          exact absurd (hb' ▸ hS) hb
        · intro h
          exact (Finset.notMem_empty ω h).elim
      rw [hempty]
      simp [condProb]
  have hsum : ∑ b : W, condProb p E ((Xu ∩ XyS) ∩ rt.eventXy yI b) =
      ∑ b ∈ S, condProb p E (Xu ∩ rt.eventXy yI b) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => by
      rw [hterm b, if_neg hb])]
    apply Finset.sum_congr rfl
    intro b hb
    rw [hterm b, if_pos hb]
  have hval : ∀ b ∈ S, condProb p E (Xu ∩ rt.eventXy yI b) =
      condProb p E Xu * (1 / (deg B.G a : ℝ)) := by
    intro b hb
    have hInter := rt.condProb_interface B hpos hE D Kfun hU uI yI huU hyB huy
      A huA hyA hH1 hH2 hnoCross hUA hBA f z a b
    rw [hInter, if_pos (hS b hb)]
  rw [hfiber]
  change ∑ b : W, condProb p E ((Xu ∩ XyS) ∩ rt.eventXy yI b) ≤
    (S.card : ℝ) / (deg B.G a : ℝ) * condProb p E Xu
  rw [hsum]
  have hsum2 : ∑ b ∈ S, condProb p E (Xu ∩ rt.eventXy yI b) =
      ∑ _b ∈ S, (condProb p E Xu * (1 / (deg B.G a : ℝ))) := by
    apply Finset.sum_congr rfl
    intro b hb
    exact hval b hb
  rw [hsum2, Finset.sum_const, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-- The images of the chosen vertex `y` in a group. -/
noncomputable def badRootHeadImage {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W) : Finset W :=
  Finset.univ.image (fun i : Fin K =>
    φ (Sum.inr (i, y)))

/-- The heads of the registered edges at `x` whose group has a non-reference
root image in `F`. -/
noncomputable def badRootGroupHeadSet {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (F : Finset W) (x : W) : Finset W :=
  (G.filter (fun φ =>
    (rt.oneBoundarySmallTree hbound hadm).refImage K rstar φ = x ∧
      ((rt.oneBoundarySmallTree hbound hadm).nonRefRoots K rstar φ ∩ F).Nonempty)).biUnion
    (fun φ => rt.badRootHeadImage hbound hadm y φ)

set_option maxHeartbeats 1000000 in
/-- The number of heads of the bad groups at `x` is at most `|F| * ε * d`. -/
lemma badRootGroupHeadSet_card_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (ε : ℝ)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar y G)
    (hload : (rt.oneBoundarySmallTree hbound hadm).LoadBound B K rstar ε G)
    (F : Finset W) (x : W) :
    ((rt.badRootGroupHeadSet hbound hadm rstar y G F x).card : ℝ) ≤
      (F.card : ℝ) * (ε * B.avgDegree) := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let Bad : Finset (st.BlowupVertex K → W) :=
    G.filter (fun φ => st.refImage K rstar φ = x ∧
      (st.nonRefRoots K rstar φ ∩ F).Nonempty)
  have hdisj : (↑Bad : Set (st.BlowupVertex K → W)).PairwiseDisjoint
      (fun φ => rt.badRootHeadImage hbound hadm y φ) := by
    intro φ hφ ψ hψ hne
    change Disjoint (rt.badRootHeadImage hbound hadm y φ)
      (rt.badRootHeadImage hbound hadm y ψ)
    rw [Finset.disjoint_left]
    intro b hbφ hbψ
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hbψ
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφ).1
    have hψG : ψ ∈ G := (Finset.mem_filter.mp hψ).1
    have hφx : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφ).2.1
    have hψx : st.refImage K rstar ψ = x := (Finset.mem_filter.mp hψ).2.1
    have hφedge : (x, b) ∈ st.groupRefEdges K rstar y φ := by
      unfold LeafRootedTree.groupRefEdges
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · exact hφx
      · exact hi
    have hψedge : (x, b) ∈ st.groupRefEdges K rstar y ψ := by
      unfold LeafRootedTree.groupRefEdges
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · exact hψx
      · exact hj
    exact (Finset.disjoint_left.mp (hvalid.2 φ hφG ψ hψG hne) hφedge hψedge).elim
  have hcard_each : ∀ φ ∈ Bad,
      (rt.badRootHeadImage hbound hadm y φ).card = K := by
    intro φ hφ
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφ).1
    have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
    have hinj : Function.Injective (fun i : Fin K => φ (Sum.inr (i, y))) := by
      intro i j hij
      have hpair : Sum.inr (i, y) = Sum.inr (j, y) := hcopy.1 hij
      have hprod : (i, y) = (j, y) := Sum.inr.inj hpair
      exact (Prod.mk.inj hprod).1
    unfold badRootHeadImage
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hcard : (rt.badRootGroupHeadSet hbound hadm rstar y G F x).card =
      ∑ φ ∈ Bad, K := by
    unfold badRootGroupHeadSet
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro φ hφ
    exact hcard_each φ hφ
  rw [hcard]
  rw [sum_const_cast Bad K]
  have hloadb := st.badGroups_load_le B K rstar ε G hload F x
  change (K : ℝ) * (Bad.card : ℝ) ≤ (F.card : ℝ) * (ε * B.avgDegree) at hloadb
  exact hloadb

set_option maxHeartbeats 1000000 in
/-- The normalized root-collision head count is at most `|F| * ε * κ`. -/
lemma badRootGroupHeadSet_ratio_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (ε κ : ℝ)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (hload : (rt.oneBoundarySmallTree hbound hadm).LoadBound B K rstar ε G)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (hposdeg : ∀ x : W, 0 < deg B.G x)
    (hε : 0 ≤ ε) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (F : Finset W) (a : W) :
    ((rt.badRootGroupHeadSet hbound hadm rstar ySt G F a).card : ℝ) /
        (deg B.G a : ℝ) ≤ (F.card : ℝ) * ε * κ := by
  classical
  have hS := rt.badRootGroupHeadSet_card_le hbound hadm B rstar ySt G ε hvalid hload F a
  have hS' : ((rt.badRootGroupHeadSet hbound hadm rstar ySt G F a).card : ℝ) ≤
      (F.card : ℝ) * ε * B.avgDegree := by
    simpa [mul_assoc] using hS
  have hdκ : B.avgDegree ≤ κ * (deg B.G a : ℝ) := by
    have h := hdeg a
    rw [div_le_iff₀ hκ] at h
    simpa [mul_comm] using h
  have hS2 : ((rt.badRootGroupHeadSet hbound hadm rstar ySt G F a).card : ℝ) ≤
      (F.card : ℝ) * ε * κ * (deg B.G a : ℝ) := by
    have hFε : 0 ≤ (F.card : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    have hmul : (F.card : ℝ) * ε * B.avgDegree ≤
        (F.card : ℝ) * ε * (κ * (deg B.G a : ℝ)) :=
      mul_le_mul_of_nonneg_left hdκ hFε
    calc
      ((rt.badRootGroupHeadSet hbound hadm rstar ySt G F a).card : ℝ)
          ≤ (F.card : ℝ) * ε * B.avgDegree := hS'
      _ ≤ (F.card : ℝ) * ε * (κ * (deg B.G a : ℝ)) := hmul
      _ = (F.card : ℝ) * ε * κ * (deg B.G a : ℝ) := by ring
  have hposa : 0 < (deg B.G a : ℝ) := by exact_mod_cast hposdeg a
  rw [div_le_iff₀ hposa]
  exact hS2

set_option maxHeartbeats 1000000 in
/-- Each group has exactly `K` distinct images of `y`. -/
lemma badRootHeadImage_card {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar y G)
    {φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W} (hφ : φ ∈ G) :
    (rt.badRootHeadImage hbound hadm y φ).card = K := by
  classical
  have hcopy : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ :=
    hvalid.1 φ hφ
  have hinj : Function.Injective (fun i : Fin K => φ (Sum.inr (i, y))) := by
    intro i j hij
    have hpair : Sum.inr (i, y) = Sum.inr (j, y) := hcopy.1 hij
    have hprod : (i, y) = (j, y) := Sum.inr.inj hpair
    exact (Prod.mk.inj hprod).1
  unfold badRootHeadImage
  rw [Finset.card_image_of_injective _ hinj]
  simp

set_option maxHeartbeats 1000000 in
/-- Head images of groups with the same reference-root image `x` are pairwise
disjoint. -/
lemma badRootHeadImage_pairwiseDisjoint_of_refImage {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (x : W)
    {H : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)}
    (hHG : H ⊆ G)
    (hHref : ∀ φ ∈ H,
      (rt.oneBoundarySmallTree hbound hadm).refImage K rstar φ = x)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar y G) :
    (↑H : Set ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)).PairwiseDisjoint
      (fun φ => rt.badRootHeadImage hbound hadm y φ) := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  intro φ hφ ψ hψ hne
  change Disjoint (rt.badRootHeadImage hbound hadm y φ)
    (rt.badRootHeadImage hbound hadm y ψ)
  rw [Finset.disjoint_left]
  intro b hbφ hbψ
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hbψ
  have hφG : φ ∈ G := hHG hφ
  have hψG : ψ ∈ G := hHG hψ
  have hφx : st.refImage K rstar φ = x := hHref φ hφ
  have hψx : st.refImage K rstar ψ = x := hHref ψ hψ
  have hφedge : (x, b) ∈ st.groupRefEdges K rstar y φ := by
    unfold LeafRootedTree.groupRefEdges
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · exact hφx
    · exact hi
  have hψedge : (x, b) ∈ st.groupRefEdges K rstar y ψ := by
    unfold LeafRootedTree.groupRefEdges
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · exact hψx
    · exact hj
  exact (Finset.disjoint_left.mp (hvalid.2 φ hφG ψ hψG hne) hφedge hψedge).elim

set_option maxHeartbeats 1000000 in
/-- The number of groups at `x` is at most `deg(x) / K`. -/
lemma groupsAtX_mul_le_degree {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar y G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 y.1)
    (x : W) :
    K * (G.filter (fun φ =>
      (rt.oneBoundarySmallTree hbound hadm).refImage K rstar φ = x)).card ≤ deg B.G x := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let H := G.filter (fun φ => st.refImage K rstar φ = x)
  have hHG : H ⊆ G := Finset.filter_subset _ _
  have hHref : ∀ φ ∈ H, st.refImage K rstar φ = x := fun φ hφ =>
    (Finset.mem_filter.mp hφ).2
  have hdisj := rt.badRootHeadImage_pairwiseDisjoint_of_refImage hbound hadm B rstar y G x
    hHG hHref hvalid
  have hcardU : (H.biUnion (fun φ => rt.badRootHeadImage hbound hadm y φ)).card =
      ∑ φ ∈ H, K := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro φ hφ
    exact rt.badRootHeadImage_card hbound hadm B rstar y G hvalid (hHG hφ)
  have hsub : H.biUnion (fun φ => rt.badRootHeadImage hbound hadm y φ) ⊆ nbrs B.G x := by
    intro b hb
    obtain ⟨φ, hφH, hbφ⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
    have hφG : φ ∈ G := hHG hφH
    have hφx : st.refImage K rstar φ = x := hHref φ hφH
    have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
    have hblow : (st.blowup K).Adj (Sum.inl rstar) (Sum.inr (i, y)) := by
      change st.G.Adj rstar.1 y.1
      exact hyadj
    have hadj : B.G.Adj (st.refImage K rstar φ) (φ (Sum.inr (i, y))) := hcopy.2.1 hblow
    have hxb : B.G.Adj x b := by
      rw [← hφx, ← hi]
      exact hadj
    exact mem_nbrs.mpr hxb
  have hcard_le : (H.biUnion (fun φ => rt.badRootHeadImage hbound hadm y φ)).card ≤
      deg B.G x := by
    have hle := Finset.card_le_card hsub
    simpa [deg] using hle
  rw [hcardU] at hcard_le
  rw [Finset.sum_const, nsmul_eq_mul] at hcard_le
  rw [Nat.mul_comm] at hcard_le
  exact hcard_le

/-- The heads of the copies whose `V`-interior meets `F`, at reference-root
image `x`. -/
noncomputable def vCollisionHeadSet {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (F : Finset W) (x : W) : Finset W :=
  (G.filter (fun φ =>
    (rt.oneBoundarySmallTree hbound hadm).refImage K rstar φ = x)).biUnion
    (fun φ => ((rt.oneBoundarySmallTree hbound hadm).interiorBadIndices K φ F).image
      (fun i : Fin K => φ (Sum.inr (i, y))))

set_option maxHeartbeats 1000000 in
/-- The normalized number of `V`-collision heads at `x` is at most
`|Inner| * |F| / K`. -/
lemma vCollisionHeadSet_card_ratio_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (y : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (F : Finset W) (x : W)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar y G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 y.1)
    (hK : 0 < K) (hdegpos : 0 < deg B.G x) :
    ((rt.vCollisionHeadSet hbound hadm rstar y G F x).card : ℝ) /
        (deg B.G x : ℝ) ≤
      ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          (F.card : ℝ)) / (K : ℝ) := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let H := G.filter (fun φ => st.refImage K rstar φ = x)
  have hdisjBig := rt.badRootHeadImage_pairwiseDisjoint_of_refImage hbound hadm B rstar y G x
    (Finset.filter_subset _ _) (fun φ hφ => (Finset.mem_filter.mp hφ).2) hvalid
  have hdisj : (↑H : Set (st.BlowupVertex K → W)).PairwiseDisjoint
      (fun φ => (st.interiorBadIndices K φ F).image
        (fun i : Fin K => φ (Sum.inr (i, y)))) := by
    intro φ hφ ψ hψ hne
    have hbig := hdisjBig hφ hψ hne
    have hsubφ : (st.interiorBadIndices K φ F).image
          (fun i : Fin K => φ (Sum.inr (i, y))) ⊆
        rt.badRootHeadImage hbound hadm y φ := by
      unfold badRootHeadImage
      exact Finset.image_subset_image (Finset.subset_univ _)
    have hsubψ : (st.interiorBadIndices K ψ F).image
          (fun i : Fin K => ψ (Sum.inr (i, y))) ⊆
        rt.badRootHeadImage hbound hadm y ψ := by
      unfold badRootHeadImage
      exact Finset.image_subset_image (Finset.subset_univ _)
    exact hbig.mono hsubφ hsubψ
  have hcard_each : ∀ φ ∈ H,
      ((st.interiorBadIndices K φ F).image
        (fun i : Fin K => φ (Sum.inr (i, y)))).card ≤
        Fintype.card st.Inner * F.card := by
    intro φ hφ
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφ).1
    have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
    have hinj : Function.Injective (fun i : Fin K => φ (Sum.inr (i, y))) := by
      intro i j hij
      have hpair : Sum.inr (i, y) = Sum.inr (j, y) := hcopy.1 hij
      have hprod : (i, y) = (j, y) := Sum.inr.inj hpair
      exact (Prod.mk.inj hprod).1
    have himg : ((st.interiorBadIndices K φ F).image
        (fun i : Fin K => φ (Sum.inr (i, y)))).card =
        (st.interiorBadIndices K φ F).card :=
      Finset.card_image_of_injective _ hinj
    rw [himg]
    exact st.interiorBadIndices_card_le K φ hcopy.1 F
  have hcardU : (rt.vCollisionHeadSet hbound hadm rstar y G F x).card =
      ∑ φ ∈ H, ((st.interiorBadIndices K φ F).image
        (fun i : Fin K => φ (Sum.inr (i, y)))).card := by
    unfold vCollisionHeadSet
    rw [Finset.card_biUnion hdisj]
  have hcard_le : (rt.vCollisionHeadSet hbound hadm rstar y G F x).card ≤
      H.card * (Fintype.card st.Inner * F.card) := by
    rw [hcardU]
    calc
      ∑ φ ∈ H, ((st.interiorBadIndices K φ F).image
          (fun i : Fin K => φ (Sum.inr (i, y)))).card
          ≤ ∑ _φ ∈ H, (Fintype.card st.Inner * F.card) :=
            Finset.sum_le_sum (fun φ hφ => hcard_each φ hφ)
      _ = H.card * (Fintype.card st.Inner * F.card) := by
            exact sum_const_nat H (Fintype.card st.Inner * F.card)
  have hdeg : K * H.card ≤ deg B.G x :=
    rt.groupsAtX_mul_le_degree hbound hadm B rstar y G hvalid hyadj x
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hdegposR : 0 < (deg B.G x : ℝ) := by exact_mod_cast hdegpos
  have hS : ((rt.vCollisionHeadSet hbound hadm rstar y G F x).card : ℝ) ≤
      (H.card : ℝ) * ((Fintype.card st.Inner : ℝ) * (F.card : ℝ)) := by
    exact_mod_cast hcard_le
  have hKH : (K : ℝ) * (H.card : ℝ) ≤ (deg B.G x : ℝ) := by exact_mod_cast hdeg
  have hHle : (H.card : ℝ) ≤ (deg B.G x : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    simpa [mul_comm] using hKH
  have hC : 0 ≤ (Fintype.card st.Inner : ℝ) * (F.card : ℝ) := by positivity
  calc
    ((rt.vCollisionHeadSet hbound hadm rstar y G F x).card : ℝ) / (deg B.G x : ℝ)
        ≤ ((H.card : ℝ) * ((Fintype.card st.Inner : ℝ) * (F.card : ℝ))) /
            (deg B.G x : ℝ) :=
          div_le_div_of_nonneg_right hS (le_of_lt hdegposR)
    _ ≤ (((deg B.G x : ℝ) / (K : ℝ)) *
            ((Fintype.card st.Inner : ℝ) * (F.card : ℝ))) / (deg B.G x : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hHle hC) (le_of_lt hdegposR)
    _ = ((Fintype.card st.Inner : ℝ) * (F.card : ℝ)) / (K : ℝ) := by
          field_simp [hKpos.ne', hdegposR.ne']

set_option maxHeartbeats 1000000 in
/-- Every head in the `V`-collision head set is adjacent to `x`. -/
lemma vCollisionHeadSet_subset_nbrs {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (F : Finset W) (x : W)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 ySt.1) :
    ∀ b ∈ rt.vCollisionHeadSet hbound hadm rstar ySt G F x, B.G.Adj x b := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  intro b hb
  unfold vCollisionHeadSet at hb
  obtain ⟨φ, hφH, hbφ⟩ := Finset.mem_biUnion.mp hb
  have hφG : φ ∈ G := (Finset.mem_filter.mp hφH).1
  have hφx : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφH).2
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
  have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
  have hφedge : (x, b) ∈ st.groupRefEdges K rstar ySt φ := by
    unfold LeafRootedTree.groupRefEdges
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · exact hφx
    · exact hi
  have hor := st.groupRefEdges_subset_orientedHostEdges B K rstar ySt hyadj hcopy hφedge
  unfold orientedHostEdges at hor
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hor
  exact hor.1

/-- The heads of the eligible copies in groups whose roots avoid `f`, at
reference-root image `x`. -/
noncomputable def eligibleHeadSet {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root) (x : W) : Finset W :=
  (G.filter (fun φ =>
    (rt.oneBoundarySmallTree hbound hadm).refImage K rstar φ = x ∧
      Disjoint (rt.oneBoundaryVroot hbound hadm φ) (rt.oneBoundaryFroot f))).biUnion
    (fun φ => (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
      (fun i : Fin K => φ (Sum.inr (i, rt.oneBoundaryInner hbound hadm))))

set_option maxHeartbeats 1000000 in
/-- The normalized number of eligible heads at `x` is at most `(k-1)/K`. -/
lemma eligibleHeadSet_card_ratio_le {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root) (x : W)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar
      (rt.oneBoundaryInner hbound hadm) G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1
      (rt.oneBoundaryInner hbound hadm).1)
    (hK : 0 < K) (hdegpos : 0 < deg B.G x)
    (hgroupElig : ∀ φ ∈ G,
      Disjoint (rt.oneBoundaryVroot hbound hadm φ) (rt.oneBoundaryFroot f) →
      (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).card ≤ k - 1) :
    ((rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f G rstar x).card : ℝ) /
        (deg B.G x : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let y := rt.oneBoundaryInner hbound hadm
  let H := G.filter (fun φ => st.refImage K rstar φ = x ∧
    Disjoint (rt.oneBoundaryVroot hbound hadm φ) (rt.oneBoundaryFroot f))
  have hHG : H ⊆ G := Finset.filter_subset _ _
  have hHref : ∀ φ ∈ H, st.refImage K rstar φ = x := fun φ hφ =>
    (Finset.mem_filter.mp hφ).2.1
  have hHroots : ∀ φ ∈ H,
      Disjoint (rt.oneBoundaryVroot hbound hadm φ) (rt.oneBoundaryFroot f) :=
    fun φ hφ => (Finset.mem_filter.mp hφ).2.2
  have hdisjBig := rt.badRootHeadImage_pairwiseDisjoint_of_refImage hbound hadm B rstar y G x
    hHG hHref hvalid
  have hdisj : (↑H : Set (st.BlowupVertex K → W)).PairwiseDisjoint
      (fun φ => (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
        (fun i : Fin K => φ (Sum.inr (i, y)))) := by
    intro φ hφ ψ hψ hne
    have hbig := hdisjBig hφ hψ hne
    have hsubφ : (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
          (fun i : Fin K => φ (Sum.inr (i, y))) ⊆
        rt.badRootHeadImage hbound hadm y φ := by
      unfold badRootHeadImage
      exact Finset.image_subset_image (Finset.subset_univ _)
    have hsubψ : (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f ψ).image
          (fun i : Fin K => ψ (Sum.inr (i, y))) ⊆
        rt.badRootHeadImage hbound hadm y ψ := by
      unfold badRootHeadImage
      exact Finset.image_subset_image (Finset.subset_univ _)
    exact hbig.mono hsubφ hsubψ
  have hcard_each : ∀ φ ∈ H,
      ((OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
        (fun i : Fin K => φ (Sum.inr (i, y)))).card ≤ k - 1 := by
    intro φ hφ
    have hφG : φ ∈ G := hHG hφ
    have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
    have hinj : Function.Injective (fun i : Fin K => φ (Sum.inr (i, y))) := by
      intro i j hij
      have hpair : Sum.inr (i, y) = Sum.inr (j, y) := hcopy.1 hij
      have hprod : (i, y) = (j, y) := Sum.inr.inj hpair
      exact (Prod.mk.inj hprod).1
    have himg : ((OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
        (fun i : Fin K => φ (Sum.inr (i, y)))).card =
        (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).card :=
      Finset.card_image_of_injective _ hinj
    rw [himg]
    exact hgroupElig φ hφG (hHroots φ hφ)
  have hcardU : (rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f G rstar x).card =
      ∑ φ ∈ H, ((OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
        (fun i : Fin K => φ (Sum.inr (i, y)))).card := by
    unfold eligibleHeadSet
    rw [Finset.card_biUnion hdisj]
  have hcard_le : (rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f G rstar x).card ≤
      H.card * (k - 1) := by
    rw [hcardU]
    calc
      ∑ φ ∈ H, ((OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).image
          (fun i : Fin K => φ (Sum.inr (i, y)))).card
          ≤ ∑ _φ ∈ H, (k - 1) :=
            Finset.sum_le_sum (fun φ hφ => hcard_each φ hφ)
      _ = H.card * (k - 1) := by
            exact sum_const_nat H (k - 1)
  let H0 := G.filter (fun φ => st.refImage K rstar φ = x)
  have hHH0 : H ⊆ H0 := by
    intro φ hφ
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hφ).1, (Finset.mem_filter.mp hφ).2.1⟩
  have hdeg0 : K * H0.card ≤ deg B.G x :=
    rt.groupsAtX_mul_le_degree hbound hadm B rstar y G hvalid hyadj x
  have hdeg : K * H.card ≤ deg B.G x :=
    le_trans (Nat.mul_le_mul_left K (Finset.card_le_card hHH0)) hdeg0
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hdegposR : 0 < (deg B.G x : ℝ) := by exact_mod_cast hdegpos
  have hS : ((rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f G rstar x).card : ℝ) ≤
      (H.card : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hKH : (K : ℝ) * (H.card : ℝ) ≤ (deg B.G x : ℝ) := by exact_mod_cast hdeg
  have hHle : (H.card : ℝ) ≤ (deg B.G x : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    simpa [mul_comm] using hKH
  have hC : 0 ≤ ((k - 1 : ℕ) : ℝ) := by positivity
  calc
    ((rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f G rstar x).card : ℝ) /
          (deg B.G x : ℝ)
        ≤ ((H.card : ℝ) * ((k - 1 : ℕ) : ℝ)) / (deg B.G x : ℝ) :=
          div_le_div_of_nonneg_right hS (le_of_lt hdegposR)
    _ ≤ (((deg B.G x : ℝ) / (K : ℝ)) * ((k - 1 : ℕ) : ℝ)) / (deg B.G x : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hHle hC) (le_of_lt hdegposR)
    _ = ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
          field_simp [hKpos.ne', hdegposR.ne']

set_option maxHeartbeats 1000000 in
/-- Every head in the eligible head set is adjacent to `x`. -/
lemma eligibleHeadSet_subset_nbrs {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar
      (rt.oneBoundaryInner hbound hadm) G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1
      (rt.oneBoundaryInner hbound hadm).1)
    (x : W) :
    ∀ b ∈ rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        f G rstar x, B.G.Adj x b := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  intro b hb
  unfold eligibleHeadSet at hb
  obtain ⟨φ, hφH, hbφ⟩ := Finset.mem_biUnion.mp hb
  have hφG : φ ∈ G := (Finset.mem_filter.mp hφH).1
  have hφx : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφH).2.1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
  have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
  have hφedge : (x, b) ∈ st.groupRefEdges K rstar
      (rt.oneBoundaryInner hbound hadm) φ := by
    unfold LeafRootedTree.groupRefEdges
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · exact hφx
    · exact hi
  have hor := st.groupRefEdges_subset_orientedHostEdges B K rstar
    (rt.oneBoundaryInner hbound hadm) hyadj hcopy hφedge
  unfold orientedHostEdges at hor
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hor
  exact hor.1

/-- The event that `(X_u, X_y)` is an unregistered oriented edge. -/
noncomputable def oneBoundaryUnregisteredEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) : Finset (rt.Sample W) :=
  let st := rt.oneBoundarySmallTree hbound hadm
  Finset.univ.filter (fun ω : rt.Sample W =>
    (ω.1 uI, ω.1 yI) ∈ st.unregisteredEdges B K rstar ySt G)

/-- The event that the registered group of `(X_u, X_y)` has a non-reference root
image meeting the root-image set of `f = W_U`. -/
noncomputable def oneBoundaryRootCollisionEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) : Finset (rt.Sample W) :=
  let st := rt.oneBoundarySmallTree hbound hadm
  Finset.univ.filter (fun ω : rt.Sample W =>
    ∃ φ ∈ G,
      st.refImage K rstar φ = ω.1 uI ∧
      (st.nonRefRoots K rstar φ ∩
          Finset.univ.image (rt.localW Uset ω)).Nonempty ∧
      ∃ i : Fin K, ω.1 yI = φ (Sum.inr (i, ySt)))

/-- The event that the `V`-interior of the selected copy meets the root-image
set of `f = W_U`. -/
noncomputable def oneBoundaryVCollisionEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) : Finset (rt.Sample W) :=
  let st := rt.oneBoundarySmallTree hbound hadm
  Finset.univ.filter (fun ω : rt.Sample W =>
    ∃ φ ∈ G,
      st.refImage K rstar φ = ω.1 uI ∧
      ∃ i ∈ st.interiorBadIndices K φ (Finset.univ.image (rt.localW Uset ω)),
        ω.1 yI = φ (Sum.inr (i, ySt)))

/-- The event that the selected copy is eligible. -/
noncomputable def oneBoundaryEligibleEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) : Finset (rt.Sample W) :=
  let st := rt.oneBoundarySmallTree hbound hadm
  Finset.univ.filter (fun ω : rt.Sample W =>
    Function.Injective (rt.localW Uset ω) ∧
    ∃ φ ∈ G,
      st.refImage K rstar φ = ω.1 uI ∧
      Disjoint (rt.oneBoundaryVroot hbound hadm φ)
        (Finset.univ.image (rt.localW Uset ω)) ∧
      ∃ i ∈ OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          (rt.localW Uset ω) φ,
        ω.1 yI = φ (Sum.inr (i, ySt)))

set_option maxHeartbeats 1000000 in
/-- Every head in the root-collision head set is adjacent to `x`. -/
lemma badRootGroupHeadSet_subset_nbrs {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (F : Finset W) (x : W)
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 ySt.1) :
    ∀ b ∈ rt.badRootGroupHeadSet hbound hadm rstar ySt G F x, B.G.Adj x b := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  intro b hb
  unfold badRootGroupHeadSet at hb
  obtain ⟨φ, hφBad, hbφ⟩ := Finset.mem_biUnion.mp hb
  have hφG : φ ∈ G := (Finset.mem_filter.mp hφBad).1
  have hφx : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφBad).2.1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
  have hcopy : st.IsClassCopy K B φ := hvalid.1 φ hφG
  have hφedge : (x, b) ∈ st.groupRefEdges K rstar ySt φ := by
    unfold LeafRootedTree.groupRefEdges
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · exact hφx
    · exact hi
  have hor := st.groupRefEdges_subset_orientedHostEdges B K rstar ySt hyadj hcopy hφedge
  unfold orientedHostEdges at hor
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hor
  exact hor.1

/-- The root-collision event at a fixed root record `f`. -/
noncomputable def oneBoundaryRootFiberEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) : Finset (rt.Sample W) :=
  Finset.univ.filter (fun ω : rt.Sample W =>
    ∃ a : W, ω.1 uI = a ∧
      ω.1 yI ∈ rt.badRootGroupHeadSet hbound hadm rstar ySt G
        (Finset.univ.image f) a)

set_option maxHeartbeats 1000000 in
/-- The root-collision event is the finite union over `f` of the `W_U = f` fiber
intersected with the root-collision event at `f`. -/
lemma oneBoundaryRootCollisionEvent_eq_biUnion {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hU : Uset ∈ rt.components D)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) :
    rt.oneBoundaryRootCollisionEvent hbound hadm rstar ySt G uI yI =
      Finset.univ.biUnion (fun f : ↥(rt.Rset Uset) → W =>
        rt.eventW D hU f ∩
          rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  ext ω
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro hω
    simp only [oneBoundaryRootCollisionEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hω
    obtain ⟨φ, hφG, href, hnon, i, hhead⟩ := hω
    refine ⟨rt.localW Uset ω, ?_, ?_⟩
    · rw [rt.eventW_eq_localW D hU]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · simp only [oneBoundaryRootFiberEvent, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨ω.1 uI, rfl, ?_⟩
      unfold badRootGroupHeadSet
      apply Finset.mem_biUnion.mpr
      refine ⟨φ, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨hφG, href, by simpa using hnon⟩
      · apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_univ _, hhead.symm⟩
  · intro hω
    obtain ⟨f, hW, hfib⟩ := hω
    have hW' : rt.localW Uset ω = f := by
      rw [rt.eventW_eq_localW D hU] at hW
      simpa [Finset.mem_filter, Finset.mem_univ] using hW
    simp only [oneBoundaryRootFiberEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hfib
    obtain ⟨a, hXu, hmem⟩ := hfib
    unfold badRootGroupHeadSet at hmem
    obtain ⟨φ, hφBad, hbφ⟩ := Finset.mem_biUnion.mp hmem
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφBad).1
    have hφa : st.refImage K rstar φ = a := (Finset.mem_filter.mp hφBad).2.1
    have hnon : (st.nonRefRoots K rstar φ ∩
        Finset.univ.image (rt.localW Uset ω)).Nonempty := by
      simpa [hW'] using (Finset.mem_filter.mp hφBad).2.2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbφ
    simp only [oneBoundaryRootCollisionEvent, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨φ, hφG, hφa.trans hXu.symm, hnon, i, hi.symm⟩

/-- The root-collision piece at a fixed head `a` and forbidden image set `F`. -/
noncomputable def oneBoundaryRootPiece {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (F : Finset W) (a : W) : Finset (rt.Sample W) :=
  rt.eventXu uI a ∩
    Finset.univ.filter (fun ω : rt.Sample W =>
      ω.1 yI ∈ rt.badRootGroupHeadSet hbound hadm rstar ySt G F a)

lemma oneBoundaryRootFiberEvent_eq_biUnion_piece {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) :
    rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f =
      Finset.univ.biUnion (fun a : W =>
        rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI
          (Finset.univ.image f) a) := by
  classical
  ext ω
  simp only [oneBoundaryRootFiberEvent, oneBoundaryRootPiece, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_inter, eventXu]

lemma oneBoundaryRootFiberEvent_inter_eventXu {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) (a : W) :
    rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f ∩ rt.eventXu uI a =
      rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI
        (Finset.univ.image f) a := by
  classical
  rw [oneBoundaryRootFiberEvent_eq_biUnion_piece]
  ext ω
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    oneBoundaryRootPiece, eventXu, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a', hXu', hmem'⟩, hXu⟩
    refine ⟨hXu, ?_⟩
    rw [← hXu, hXu']
    exact hmem'
  · rintro ⟨hXu, hmem⟩
    exact ⟨⟨a, hXu, hmem⟩, hXu⟩

lemma oneBoundaryRootCollisionEvent_inter_localW_eq {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hU : Uset ∈ rt.components D)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) :
    rt.oneBoundaryRootCollisionEvent hbound hadm rstar ySt G uI yI ∩
        Finset.univ.filter (fun ω : rt.Sample W => rt.localW Uset ω = f) =
      rt.eventW D hU f ∩
        rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f := by
  classical
  rw [rt.oneBoundaryRootCollisionEvent_eq_biUnion hbound hadm D hU rstar ySt G uI yI]
  ext ω
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨g, hWg, hRg⟩, hL⟩
    have hg : g = f := by
      have hWg' := (rt.eventW_mem_iff_localW D hU g ω).mp hWg
      rw [hWg'] at hL
      exact hL
    subst g
    exact ⟨hWg, hRg⟩
  · rintro ⟨hWf, hRf⟩
    have hL := (rt.eventW_mem_iff_localW D hU f ω).mp hWf
    exact ⟨⟨f, hWf, hRf⟩, hL⟩

set_option maxHeartbeats 1000000 in
/-- The conditional probability of the root-collision event at a fixed root
record `f` is at most `|R_U| * ε * κ`. -/
lemma condProb_oneBoundaryRootFiber_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (ε κ : ℝ)
    (hload : (rt.oneBoundarySmallTree hbound hadm).LoadBound B K rstar ε G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 ySt.1)
    (hε : 0 ≤ ε) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (f : ↥(rt.Rset Uset) → W) (z : ↥(rt.Bset Uset \ {yI.1}) → W) :
    condProb (rt.innerPhaseLaw B hpos hE D Kfun)
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f)
      ≤ ((rt.Rset Uset).card : ℝ) * ε * κ := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let E := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let F : Finset W := Finset.univ.image f
  let R := rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f
  have hFcard : F.card ≤ (rt.Rset Uset).card := by
    calc
      F.card ≤ (Finset.univ : Finset ↥(rt.Rset Uset)).card := by
        dsimp [F]
        exact Finset.card_image_le
      _ = (rt.Rset Uset).card := by simp
  have hsum : condProb p E R =
      ∑ a : W, condProb p E
        (rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI F a) := by
    dsimp only [R]
    rw [condProb_eq_sum_condProb_fiber p E
      (rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f)
      (fun ω : rt.Sample W => ω.1 uI)]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [F]
    change condProb p E
        (rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f ∩
          rt.eventXu uI a) =
      condProb p E
        (rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI
          (Finset.univ.image f) a)
    rw [rt.oneBoundaryRootFiberEvent_inter_eventXu hbound hadm rstar ySt G uI yI f a]
  have hpiece : ∀ a : W,
      condProb p E (rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI F a) ≤
        (F.card : ℝ) * ε * κ * condProb p E (rt.eventXu uI a) := by
    intro a
    have hcond := rt.condProb_eventXy_mem_le B hpos hE D Kfun hU uI yI huU hyB huy
      A huA hyA hH1 hH2 hnoCross hUA hBA f z a
      (rt.badRootGroupHeadSet hbound hadm rstar ySt G F a)
      (rt.badRootGroupHeadSet_subset_nbrs hbound hadm B rstar ySt G F a hvalid hyadj)
    have hratio := rt.badRootGroupHeadSet_ratio_le hbound hadm B rstar ySt G ε κ
      hvalid hload hdeg hpos hε hκ hd F a
    have hnonneg : 0 ≤ condProb p E (rt.eventXu uI a) :=
      condProb_nonneg p E (rt.eventXu uI a)
    calc
      condProb p E (rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI F a)
          = condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
              (rt.eventXu uI a ∩ Finset.univ.filter (fun ω : rt.Sample W =>
                ω.1 yI ∈ rt.badRootGroupHeadSet hbound hadm rstar ySt G F a)) := by
            simp only [oneBoundaryRootPiece]
            rfl
      _ ≤ ((rt.badRootGroupHeadSet hbound hadm rstar ySt G F a).card : ℝ) /
            (deg B.G a : ℝ) *
            condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
              (rt.eventXu uI a) := hcond
      _ ≤ ((F.card : ℝ) * ε * κ) * condProb p E (rt.eventXu uI a) := by
        apply mul_le_mul_of_nonneg_right hratio hnonneg
  have hsum_le : ∑ a : W,
        condProb p E (rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI F a) ≤
      ∑ a : W, (F.card : ℝ) * ε * κ * condProb p E (rt.eventXu uI a) :=
    Finset.sum_le_sum (fun a _ => hpiece a)
  have hsum_cond : ∑ a : W, condProb p E (rt.eventXu uI a) ≤ 1 := by
    have hfiber := LeafCondition.condProb_eq_sum_condProb_fiber p E Finset.univ
      (fun ω : rt.Sample W => ω.1 uI)
    have hsets : ∀ a : W,
        Finset.univ ∩ (Finset.univ.filter (fun ω : rt.Sample W => ω.1 uI = a)) =
          rt.eventXu uI a := by
      intro a
      ext ω
      simp only [Finset.mem_inter, Finset.mem_univ, Finset.mem_filter, true_and]
      change (ω.1 uI = a) ↔
        (ω ∈ Finset.univ.filter (fun ω : rt.Sample W => ω.1 uI = a))
      simp
    have hsum_eq : ∑ a : W, condProb p E (rt.eventXu uI a) =
        condProb p E Finset.univ := by
      rw [hfiber]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      exact (hsets a).symm
    rw [hsum_eq]
    exact condProb_univ_le_one p E
  have hfac : ∑ a : W, (F.card : ℝ) * ε * κ * condProb p E (rt.eventXu uI a) =
      (F.card : ℝ) * ε * κ * ∑ a : W, condProb p E (rt.eventXu uI a) := by
    rw [Finset.mul_sum]
  have hFcardR : (F.card : ℝ) ≤ ((rt.Rset Uset).card : ℝ) := by exact_mod_cast hFcard
  have hc_nonneg : 0 ≤ (F.card : ℝ) * ε * κ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (le_of_lt hκ)
  calc
    condProb p E R
        = ∑ a : W, condProb p E
            (rt.oneBoundaryRootPiece hbound hadm rstar ySt G uI yI F a) := hsum
    _ ≤ ∑ a : W, (F.card : ℝ) * ε * κ * condProb p E (rt.eventXu uI a) := hsum_le
    _ = (F.card : ℝ) * ε * κ * ∑ a : W, condProb p E (rt.eventXu uI a) := hfac
    _ ≤ (F.card : ℝ) * ε * κ * 1 := by
      apply mul_le_mul_of_nonneg_left hsum_cond hc_nonneg
    _ = (F.card : ℝ) * ε * κ := by ring
    _ ≤ ((rt.Rset Uset).card : ℝ) * ε * κ := by
      have h := mul_le_mul_of_nonneg_right hFcardR (mul_nonneg hε (le_of_lt hκ))
      simpa [mul_assoc] using h

set_option maxHeartbeats 1000000 in
/-- The root-collision event probability is at most `|R_U| * ε * κ`. -/
lemma oneBoundaryRootCollisionEvent_prob_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (ε κ : ℝ)
    (hload : (rt.oneBoundarySmallTree hbound hadm).LoadBound B K rstar ε G)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 ySt.1)
    (hε : 0 ≤ ε) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (z : ↥(rt.Bset Uset \ {yI.1}) → W) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryRootCollisionEvent hbound hadm rstar ySt G uI yI)
      ≤ ((rt.Rset Uset).card : ℝ) * ε * κ := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let Root := rt.oneBoundaryRootCollisionEvent hbound hadm rstar ySt G uI yI
  have hZ : rt.eventZ Uset yI.1 z = Finset.univ :=
    rt.eventZ_eq_univ_of_card_one hbound yI hyB z
  have hsumRoot : ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) ≤ 1 := by
    have hfiber := LeafCondition.prob_eq_sum_prob_fiber p Finset.univ
      (fun ω : rt.Sample W => rt.localW Uset ω)
    have hEq : ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) =
        ∑ f : ↥(rt.Rset Uset) → W,
          p.prob (Finset.univ ∩ Finset.univ.filter (fun ω : rt.Sample W =>
            rt.localW Uset ω = f)) := by
      apply Finset.sum_congr rfl
      intro f _
      congr 1
      rw [rt.eventW_eq_localW D hU f]
      ext ω
      simp
    rw [hEq, ← hfiber]
    rw [p.prob_univ]
  have hmain : p.prob Root =
      ∑ f : ↥(rt.Rset Uset) → W,
        p.prob (rt.eventW D hU f ∩
          rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) := by
    rw [LeafCondition.prob_eq_sum_prob_fiber p Root (fun ω : rt.Sample W => rt.localW Uset ω)]
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    rw [rt.oneBoundaryRootCollisionEvent_inter_localW_eq hbound hadm D hU rstar ySt G uI yI f]
  have hterm : ∀ f : ↥(rt.Rset Uset) → W,
      p.prob (rt.eventW D hU f ∩
        rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) ≤
        ((rt.Rset Uset).card : ℝ) * ε * κ * p.prob (rt.eventW D hU f) := by
    intro f
    have hprob := prob_inter_eq_prob_mul_condProb p (rt.eventW D hU f)
      (rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f)
    have hcond := rt.condProb_oneBoundaryRootFiber_le hbound hadm B hpos hE D Kfun hU
      uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar ySt G hvalid
      ε κ hload hyadj hε hκ hd hdeg f z
    have hcond' : condProb p (rt.eventW D hU f)
        (rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) ≤
          ((rt.Rset Uset).card : ℝ) * ε * κ := by
      simpa [hZ, p] using hcond
    calc
      p.prob (rt.eventW D hU f ∩
            rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f)
          = p.prob (rt.eventW D hU f) *
              condProb p (rt.eventW D hU f)
                (rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) := hprob
      _ ≤ p.prob (rt.eventW D hU f) * (((rt.Rset Uset).card : ℝ) * ε * κ) := by
        apply mul_le_mul_of_nonneg_left hcond' (p.prob_nonneg _)
      _ = ((rt.Rset Uset).card : ℝ) * ε * κ * p.prob (rt.eventW D hU f) := by ring
  have hsum_le : ∑ f : ↥(rt.Rset Uset) → W,
        p.prob (rt.eventW D hU f ∩
          rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) ≤
      ∑ f : ↥(rt.Rset Uset) → W,
        ((rt.Rset Uset).card : ℝ) * ε * κ * p.prob (rt.eventW D hU f) :=
    Finset.sum_le_sum (fun f _ => hterm f)
  have hfac : ∑ f : ↥(rt.Rset Uset) → W,
        ((rt.Rset Uset).card : ℝ) * ε * κ * p.prob (rt.eventW D hU f) =
      ((rt.Rset Uset).card : ℝ) * ε * κ *
        ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) := by
    rw [Finset.mul_sum]
  have hc : 0 ≤ ((rt.Rset Uset).card : ℝ) * ε * κ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (le_of_lt hκ)
  calc
    p.prob Root = ∑ f : ↥(rt.Rset Uset) → W,
        p.prob (rt.eventW D hU f ∩
          rt.oneBoundaryRootFiberEvent hbound hadm rstar ySt G uI yI f) := hmain
    _ ≤ ∑ f : ↥(rt.Rset Uset) → W,
        ((rt.Rset Uset).card : ℝ) * ε * κ * p.prob (rt.eventW D hU f) := hsum_le
    _ = ((rt.Rset Uset).card : ℝ) * ε * κ *
        ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) := hfac
    _ ≤ ((rt.Rset Uset).card : ℝ) * ε * κ * 1 := by
      apply mul_le_mul_of_nonneg_left hsumRoot hc
    _ = ((rt.Rset Uset).card : ℝ) * ε * κ := by ring

/-- The `V`-collision event at a fixed forbidden image set `F`. -/
noncomputable def oneBoundaryVFiberEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (F : Finset W) : Finset (rt.Sample W) :=
  Finset.univ.filter (fun ω : rt.Sample W =>
    ∃ a : W, ω.1 uI = a ∧
      ω.1 yI ∈ rt.vCollisionHeadSet hbound hadm rstar ySt G F a)

/-- The `V`-collision piece at a fixed `a` and `F`. -/
noncomputable def oneBoundaryVPiece {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (F : Finset W) (a : W) : Finset (rt.Sample W) :=
  rt.eventXu uI a ∩
    Finset.univ.filter (fun ω : rt.Sample W =>
      ω.1 yI ∈ rt.vCollisionHeadSet hbound hadm rstar ySt G F a)

lemma oneBoundaryVFiberEvent_eq_biUnion_piece {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (F : Finset W) :
    rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI F =
      Finset.univ.biUnion (fun a : W =>
        rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a) := by
  classical
  ext ω
  simp only [oneBoundaryVFiberEvent, oneBoundaryVPiece, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_inter, eventXu]

lemma oneBoundaryVFiberEvent_inter_eventXu {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (F : Finset W) (a : W) :
    rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI F ∩ rt.eventXu uI a =
      rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a := by
  classical
  rw [oneBoundaryVFiberEvent_eq_biUnion_piece]
  ext ω
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    oneBoundaryVPiece, eventXu, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a', hXu', hmem'⟩, hXu⟩
    refine ⟨hXu, ?_⟩
    rw [← hXu, hXu']
    exact hmem'
  · rintro ⟨hXu, hmem⟩
    exact ⟨⟨a, hXu, hmem⟩, hXu⟩

set_option maxHeartbeats 1000000 in
/-- The `V`-collision event is the finite union over `f` of the `W_U = f` fiber
intersected with the `V`-collision event at `f`. -/
lemma oneBoundaryVCollisionEvent_eq_biUnion {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hU : Uset ∈ rt.components D)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) :
    rt.oneBoundaryVCollisionEvent hbound hadm rstar ySt G uI yI =
      Finset.univ.biUnion (fun f : ↥(rt.Rset Uset) → W =>
        rt.eventW D hU f ∩
          rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
            (Finset.univ.image f)) := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  ext ω
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro hω
    simp only [oneBoundaryVCollisionEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hω
    obtain ⟨φ, hφG, href, i, hiBad, hhead⟩ := hω
    refine ⟨rt.localW Uset ω, ?_, ?_⟩
    · rw [rt.eventW_eq_localW D hU]
      simp
    · simp only [oneBoundaryVFiberEvent, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨ω.1 uI, rfl, ?_⟩
      unfold vCollisionHeadSet
      apply Finset.mem_biUnion.mpr
      refine ⟨φ, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨hφG, href⟩
      · apply Finset.mem_image.mpr
        refine ⟨i, hiBad, hhead.symm⟩
  · intro hω
    obtain ⟨f, hW, hfib⟩ := hω
    have hW' : rt.localW Uset ω = f := by
      rw [rt.eventW_eq_localW D hU] at hW
      simpa [Finset.mem_filter, Finset.mem_univ] using hW
    simp only [oneBoundaryVFiberEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hfib
    obtain ⟨a, hXu, hmem⟩ := hfib
    unfold vCollisionHeadSet at hmem
    obtain ⟨φ, hφBad, hbφ⟩ := Finset.mem_biUnion.mp hmem
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφBad).1
    have hφa : st.refImage K rstar φ = a := (Finset.mem_filter.mp hφBad).2
    obtain ⟨i, hiBad, hi⟩ := Finset.mem_image.mp hbφ
    have hiBad' : i ∈ st.interiorBadIndices K φ
        (Finset.univ.image (rt.localW Uset ω)) := by
      have h := hiBad
      rw [← hW'] at h
      exact h
    simp only [oneBoundaryVCollisionEvent, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨φ, hφG, hφa.trans hXu.symm, i, hiBad', hi.symm⟩

lemma oneBoundaryVCollisionEvent_inter_localW_eq {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (D : Finset V) (hU : Uset ∈ rt.components D)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI yI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) :
    rt.oneBoundaryVCollisionEvent hbound hadm rstar ySt G uI yI ∩
        Finset.univ.filter (fun ω : rt.Sample W => rt.localW Uset ω = f) =
      rt.eventW D hU f ∩
        rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
          (Finset.univ.image f) := by
  classical
  rw [rt.oneBoundaryVCollisionEvent_eq_biUnion hbound hadm D hU rstar ySt G uI yI]
  ext ω
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨g, hWg, hRg⟩, hL⟩
    have hg : g = f := by
      have hWg' := (rt.eventW_mem_iff_localW D hU g ω).mp hWg
      rw [hWg'] at hL
      exact hL
    subst g
    exact ⟨hWg, hRg⟩
  · rintro ⟨hWf, hRf⟩
    have hL := (rt.eventW_mem_iff_localW D hU f ω).mp hWf
    exact ⟨⟨f, hWf, hRf⟩, hL⟩

set_option maxHeartbeats 1000000 in
/-- For a fixed root record `f`, the conditional probability of the `V`-collision
event is at most `|Inner| * |R_U| / K`. -/
lemma condProb_oneBoundaryVFiber_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (hK : 0 < K)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 ySt.1)
    (f : ↥(rt.Rset Uset) → W) (z : ↥(rt.Bset Uset \ {yI.1}) → W) :
    condProb (rt.innerPhaseLaw B hpos hE D Kfun)
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
          (Finset.univ.image f))
      ≤ ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let E := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let F : Finset W := Finset.univ.image f
  let R := rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI F
  have hFcard : F.card ≤ (rt.Rset Uset).card := by
    calc
      F.card ≤ (Finset.univ : Finset ↥(rt.Rset Uset)).card := by
        dsimp [F]
        exact Finset.card_image_le
      _ = (rt.Rset Uset).card := by simp
  have hsum : condProb p E R =
      ∑ a : W, condProb p E
        (rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a) := by
    dsimp only [R]
    rw [condProb_eq_sum_condProb_fiber p E
      (rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI F)
      (fun ω : rt.Sample W => ω.1 uI)]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [F]
    change condProb p E
        (rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
          (Finset.univ.image f) ∩ rt.eventXu uI a) =
      condProb p E
        (rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI
          (Finset.univ.image f) a)
    rw [rt.oneBoundaryVFiberEvent_inter_eventXu hbound hadm rstar ySt G uI yI
      (Finset.univ.image f) a]
  have hpiece : ∀ a : W,
      condProb p E (rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a) ≤
        (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) *
          condProb p E (rt.eventXu uI a) := by
    intro a
    have hcond := rt.condProb_eventXy_mem_le B hpos hE D Kfun hU uI yI huU hyB huy
      A huA hyA hH1 hH2 hnoCross hUA hBA f z a
      (rt.vCollisionHeadSet hbound hadm rstar ySt G F a)
      (rt.vCollisionHeadSet_subset_nbrs hbound hadm B rstar ySt G F a hvalid hyadj)
    have hratio := rt.vCollisionHeadSet_card_ratio_le hbound hadm B rstar ySt G F a
      hvalid hyadj hK (hpos a)
    have hFcardR : (F.card : ℝ) ≤ ((rt.Rset Uset).card : ℝ) := by exact_mod_cast hFcard
    have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
    have hinner_nonneg : 0 ≤ (Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) :=
      Nat.cast_nonneg _
    have hratio' : ((rt.vCollisionHeadSet hbound hadm rstar ySt G F a).card : ℝ) /
        (deg B.G a : ℝ) ≤
        (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) := by
      calc
        ((rt.vCollisionHeadSet hbound hadm rstar ySt G F a).card : ℝ) /
            (deg B.G a : ℝ)
            ≤ ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
                (F.card : ℝ)) / (K : ℝ) := hratio
        _ ≤ ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
              ((rt.Rset Uset).card : ℝ)) / (K : ℝ) := by
            apply div_le_div_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hFcardR hinner_nonneg
            · exact le_of_lt hKpos
    have hnonneg : 0 ≤ condProb p E (rt.eventXu uI a) :=
      condProb_nonneg p E (rt.eventXu uI a)
    calc
      condProb p E (rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a)
          = condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
              (rt.eventXu uI a ∩ Finset.univ.filter (fun ω : rt.Sample W =>
                ω.1 yI ∈ rt.vCollisionHeadSet hbound hadm rstar ySt G F a)) := by
            simp only [oneBoundaryVPiece]
            rfl
      _ ≤ ((rt.vCollisionHeadSet hbound hadm rstar ySt G F a).card : ℝ) /
            (deg B.G a : ℝ) *
            condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
              (rt.eventXu uI a) := hcond
      _ ≤ ((((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
              ((rt.Rset Uset).card : ℝ)) / (K : ℝ))) *
            condProb p E (rt.eventXu uI a) := by
        apply mul_le_mul_of_nonneg_right hratio' hnonneg
  have hsum_le : ∑ a : W,
        condProb p E (rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a) ≤
      ∑ a : W, (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) *
        condProb p E (rt.eventXu uI a) :=
    Finset.sum_le_sum (fun a _ => hpiece a)
  have hsum_cond : ∑ a : W, condProb p E (rt.eventXu uI a) ≤ 1 := by
    have hfiber := LeafCondition.condProb_eq_sum_condProb_fiber p E Finset.univ
      (fun ω : rt.Sample W => ω.1 uI)
    have hsets : ∀ a : W,
        Finset.univ ∩ (Finset.univ.filter (fun ω : rt.Sample W => ω.1 uI = a)) =
          rt.eventXu uI a := by
      intro a
      ext ω
      simp only [Finset.mem_inter, Finset.mem_univ, Finset.mem_filter, true_and]
      change (ω.1 uI = a) ↔
        (ω ∈ Finset.univ.filter (fun ω : rt.Sample W => ω.1 uI = a))
      simp
    have hsum_eq : ∑ a : W, condProb p E (rt.eventXu uI a) =
        condProb p E Finset.univ := by
      rw [hfiber]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      exact (hsets a).symm
    rw [hsum_eq]
    exact condProb_univ_le_one p E
  have hfac : ∑ a : W, (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) *
        condProb p E (rt.eventXu uI a) =
      (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) *
        ∑ a : W, condProb p E (rt.eventXu uI a) := by
    rw [Finset.mul_sum]
  have hc : 0 ≤ ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
      ((rt.Rset Uset).card : ℝ)) / (K : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (le_of_lt (by exact_mod_cast hK : 0 < (K : ℝ)))
  calc
    condProb p E R
        = ∑ a : W, condProb p E
            (rt.oneBoundaryVPiece hbound hadm rstar ySt G uI yI F a) := hsum
    _ ≤ ∑ a : W, (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) *
          condProb p E (rt.eventXu uI a) := hsum_le
    _ = (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) *
          ∑ a : W, condProb p E (rt.eventXu uI a) := hfac
    _ ≤ (((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ)) * 1 := by
      apply mul_le_mul_of_nonneg_left hsum_cond hc
    _ = ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) := by ring

set_option maxHeartbeats 1000000 in
/-- The `V`-collision event probability is at most `|Inner| * |R_U| / K`. -/
lemma oneBoundaryVCollisionEvent_prob_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar ySt G)
    (hK : 0 < K)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1 ySt.1)
    (z : ↥(rt.Bset Uset \ {yI.1}) → W) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryVCollisionEvent hbound hadm rstar ySt G uI yI)
      ≤ ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let Root := rt.oneBoundaryVCollisionEvent hbound hadm rstar ySt G uI yI
  let C : ℝ := ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
    ((rt.Rset Uset).card : ℝ)) / (K : ℝ)
  have hZ : rt.eventZ Uset yI.1 z = Finset.univ :=
    rt.eventZ_eq_univ_of_card_one hbound yI hyB z
  have hsumRoot : ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) ≤ 1 := by
    have hfiber := LeafCondition.prob_eq_sum_prob_fiber p Finset.univ
      (fun ω : rt.Sample W => rt.localW Uset ω)
    have hEq : ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) =
        ∑ f : ↥(rt.Rset Uset) → W,
          p.prob (Finset.univ ∩ Finset.univ.filter (fun ω : rt.Sample W =>
            rt.localW Uset ω = f)) := by
      apply Finset.sum_congr rfl
      intro f _
      congr 1
      rw [rt.eventW_eq_localW D hU f]
      ext ω
      simp
    rw [hEq, ← hfiber, p.prob_univ]
  have hmain : p.prob Root =
      ∑ f : ↥(rt.Rset Uset) → W,
        p.prob (rt.eventW D hU f ∩
          rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
            (Finset.univ.image f)) := by
    rw [LeafCondition.prob_eq_sum_prob_fiber p Root (fun ω : rt.Sample W => rt.localW Uset ω)]
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    rw [rt.oneBoundaryVCollisionEvent_inter_localW_eq hbound hadm D hU rstar ySt G uI yI f]
  have hterm : ∀ f : ↥(rt.Rset Uset) → W,
      p.prob (rt.eventW D hU f ∩
        rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
          (Finset.univ.image f)) ≤
        C * p.prob (rt.eventW D hU f) := by
    intro f
    have hprob := prob_inter_eq_prob_mul_condProb p (rt.eventW D hU f)
      (rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
        (Finset.univ.image f))
    have hcond := rt.condProb_oneBoundaryVFiber_le hbound hadm B hpos hE D Kfun hU
      uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar ySt G hvalid
      hK hyadj f z
    have hcond' : condProb p (rt.eventW D hU f)
        (rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
          (Finset.univ.image f)) ≤ C := by
      simpa [hZ, p, C] using hcond
    calc
      p.prob (rt.eventW D hU f ∩
            rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
              (Finset.univ.image f))
          = p.prob (rt.eventW D hU f) *
              condProb p (rt.eventW D hU f)
                (rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
                  (Finset.univ.image f)) := hprob
      _ ≤ p.prob (rt.eventW D hU f) * C := by
        apply mul_le_mul_of_nonneg_left hcond' (p.prob_nonneg _)
      _ = C * p.prob (rt.eventW D hU f) := by ring
  have hsum_le : ∑ f : ↥(rt.Rset Uset) → W,
        p.prob (rt.eventW D hU f ∩
          rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
            (Finset.univ.image f)) ≤
      ∑ f : ↥(rt.Rset Uset) → W, C * p.prob (rt.eventW D hU f) :=
    Finset.sum_le_sum (fun f _ => hterm f)
  have hfac : ∑ f : ↥(rt.Rset Uset) → W, C * p.prob (rt.eventW D hU f) =
      C * ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) := by
    rw [Finset.mul_sum]
  have hc : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (le_of_lt (by exact_mod_cast hK : 0 < (K : ℝ)))
  calc
    p.prob Root = ∑ f : ↥(rt.Rset Uset) → W,
        p.prob (rt.eventW D hU f ∩
          rt.oneBoundaryVFiberEvent hbound hadm rstar ySt G uI yI
            (Finset.univ.image f)) := hmain
    _ ≤ ∑ f : ↥(rt.Rset Uset) → W, C * p.prob (rt.eventW D hU f) := hsum_le
    _ = C * ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) := hfac
    _ ≤ C * 1 := by apply mul_le_mul_of_nonneg_left hsumRoot hc
    _ = C := by ring
    _ = ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
        ((rt.Rset Uset).card : ℝ)) / (K : ℝ) := rfl

/-- The eligibility event at a fixed root record `f`. -/
noncomputable def oneBoundaryEligibleFiberEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) : Finset (rt.Sample W) :=
  Finset.univ.filter (fun ω : rt.Sample W =>
    ∃ a : W, ω.1 uI = a ∧
      ω.1 yI ∈ rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        f G rstar a)

/-- The eligibility piece at a fixed root record `f` and head `a`. -/
noncomputable def oneBoundaryEligiblePiece {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) (a : W) : Finset (rt.Sample W) :=
  rt.eventXu uI a ∩
    Finset.univ.filter (fun ω : rt.Sample W =>
      ω.1 yI ∈ rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        f G rstar a)

lemma oneBoundaryEligibleFiberEvent_eq_biUnion_piece {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) :
    rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        rstar ySt G uI f =
      Finset.univ.biUnion (fun a : W =>
        rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar ySt G uI f a) := by
  classical
  ext ω
  simp only [oneBoundaryEligibleFiberEvent, oneBoundaryEligiblePiece, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_inter, eventXu]

lemma oneBoundaryEligibleFiberEvent_inter_eventXu {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (ySt : (rt.oneBoundarySmallTree hbound hadm).Inner)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) (f : ↥(rt.Rset Uset) → W) (a : W) :
    rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        rstar ySt G uI f ∩ rt.eventXu uI a =
      rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        rstar ySt G uI f a := by
  classical
  rw [oneBoundaryEligibleFiberEvent_eq_biUnion_piece]
  ext ω
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    oneBoundaryEligiblePiece, eventXu, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a', hXu', hmem'⟩, hXu⟩
    refine ⟨hXu, ?_⟩
    rw [← hXu, hXu']
    exact hmem'
  · rintro ⟨hXu, hmem⟩
    exact ⟨⟨a, hXu, hmem⟩, hXu⟩

set_option maxHeartbeats 1000000 in
/-- For a fixed root record `f`, the conditional probability of the eligibility
event is at most `(k - 1) / K`. -/
lemma condProb_oneBoundaryEligibleFiber_le {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar
      (rt.oneBoundaryInner hbound hadm) G)
    (hK : 0 < K)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1
      (rt.oneBoundaryInner hbound hadm).1)
    (f : ↥(rt.Rset Uset) → W) (z : ↥(rt.Bset Uset \ {yI.1}) → W)
    (hgroupElig : ∀ φ ∈ G,
      Disjoint (rt.oneBoundaryVroot hbound hadm φ) (rt.oneBoundaryFroot f) →
      (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).card ≤ k - 1) :
    condProb (rt.innerPhaseLaw B hpos hE D Kfun)
        (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
        (rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar (rt.oneBoundaryInner hbound hadm) G uI f)
      ≤ ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let E := rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z
  let R := rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
    rstar (rt.oneBoundaryInner hbound hadm) G uI f
  have hsum : condProb p E R =
      ∑ a : W, condProb p E
        (rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar (rt.oneBoundaryInner hbound hadm) G uI f a) := by
    dsimp only [R]
    rw [condProb_eq_sum_condProb_fiber p E
      (rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        rstar (rt.oneBoundaryInner hbound hadm) G uI f)
      (fun ω : rt.Sample W => ω.1 uI)]
    apply Finset.sum_congr rfl
    intro a _
    change condProb p E
        (rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar (rt.oneBoundaryInner hbound hadm) G uI f ∩ rt.eventXu uI a) =
      condProb p E
        (rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar (rt.oneBoundaryInner hbound hadm) G uI f a)
    rw [rt.oneBoundaryEligibleFiberEvent_inter_eventXu]
  have hpiece : ∀ a : W,
      condProb p E
          (rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
            rstar (rt.oneBoundaryInner hbound hadm) G uI f a) ≤
        (((k - 1 : ℕ) : ℝ) / (K : ℝ)) * condProb p E (rt.eventXu uI a) := by
    intro a
    have hcond := rt.condProb_eventXy_mem_le B hpos hE D Kfun hU uI yI huU hyB huy
      A huA hyA hH1 hH2 hnoCross hUA hBA f z a
      (rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        f G rstar a)
      (rt.eligibleHeadSet_subset_nbrs hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        f rstar G hvalid hyadj a)
    have hratio := rt.eligibleHeadSet_card_ratio_le hbound hadm B hpos hE D Kfun h hU
      yI hyB τ z0 f G rstar a hvalid hyadj hK (hpos a) hgroupElig
    have hnonneg : 0 ≤ condProb p E (rt.eventXu uI a) :=
      condProb_nonneg p E (rt.eventXu uI a)
    calc
      condProb p E
          (rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
            rstar (rt.oneBoundaryInner hbound hadm) G uI f a)
          = condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
              (rt.eventXu uI a ∩ Finset.univ.filter (fun ω : rt.Sample W =>
                ω.1 yI ∈ rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB
                  τ z0 f G rstar a)) := by
            simp only [oneBoundaryEligiblePiece]
            rfl
      _ ≤ ((rt.eligibleHeadSet hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
              f G rstar a).card : ℝ) / (deg B.G a : ℝ) *
            condProb p (rt.eventW D hU f ∩ rt.eventZ Uset yI.1 z)
              (rt.eventXu uI a) := hcond
      _ ≤ (((k - 1 : ℕ) : ℝ) / (K : ℝ)) * condProb p E (rt.eventXu uI a) := by
        apply mul_le_mul_of_nonneg_right hratio hnonneg
  have hsum_le : ∑ a : W,
        condProb p E
          (rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
            rstar (rt.oneBoundaryInner hbound hadm) G uI f a) ≤
      ∑ a : W, (((k - 1 : ℕ) : ℝ) / (K : ℝ)) * condProb p E (rt.eventXu uI a) :=
    Finset.sum_le_sum (fun a _ => hpiece a)
  have hsum_cond : ∑ a : W, condProb p E (rt.eventXu uI a) ≤ 1 := by
    have hfiber := LeafCondition.condProb_eq_sum_condProb_fiber p E Finset.univ
      (fun ω : rt.Sample W => ω.1 uI)
    have hsets : ∀ a : W,
        Finset.univ ∩ (Finset.univ.filter (fun ω : rt.Sample W => ω.1 uI = a)) =
          rt.eventXu uI a := by
      intro a
      ext ω
      simp only [Finset.mem_inter, Finset.mem_univ, Finset.mem_filter, true_and]
      change (ω.1 uI = a) ↔
        (ω ∈ Finset.univ.filter (fun ω : rt.Sample W => ω.1 uI = a))
      simp
    have hsum_eq : ∑ a : W, condProb p E (rt.eventXu uI a) =
        condProb p E Finset.univ := by
      rw [hfiber]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      exact (hsets a).symm
    rw [hsum_eq]
    exact condProb_univ_le_one p E
  have hfac : ∑ a : W, (((k - 1 : ℕ) : ℝ) / (K : ℝ)) *
        condProb p E (rt.eventXu uI a) =
      (((k - 1 : ℕ) : ℝ) / (K : ℝ)) *
        ∑ a : W, condProb p E (rt.eventXu uI a) := by
    rw [Finset.mul_sum]
  have hc : 0 ≤ ((k - 1 : ℕ) : ℝ) / (K : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (by exact_mod_cast hK : 0 < (K : ℝ)))
  calc
    condProb p E R
        = ∑ a : W,
            condProb p E
              (rt.oneBoundaryEligiblePiece hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
                rstar (rt.oneBoundaryInner hbound hadm) G uI f a) := hsum
    _ ≤ ∑ a : W, (((k - 1 : ℕ) : ℝ) / (K : ℝ)) * condProb p E (rt.eventXu uI a) :=
      hsum_le
    _ = (((k - 1 : ℕ) : ℝ) / (K : ℝ)) * ∑ a : W, condProb p E (rt.eventXu uI a) := hfac
    _ ≤ (((k - 1 : ℕ) : ℝ) / (K : ℝ)) * 1 := by
      apply mul_le_mul_of_nonneg_left hsum_cond hc
    _ = ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by ring

set_option maxHeartbeats 1000000 in
/-- The eligibility event probability is at most `(k - 1) / K`. -/
lemma oneBoundaryEligibleEvent_prob_le {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar
      (rt.oneBoundaryInner hbound hadm) G)
    (hK : 0 < K)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1
      (rt.oneBoundaryInner hbound hadm).1)
    (hk : 0 < k)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B)
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (hφ_colG : ∀ φ ∈ G, ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar (rt.oneBoundaryInner hbound hadm) G uI)
      ≤ ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let E := rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
    rstar (rt.oneBoundaryInner hbound hadm) G uI
  let I : Finset (↥(rt.Rset Uset) → W) :=
    Finset.univ.filter (fun f : ↥(rt.Rset Uset) → W => Function.Injective f)
  let Fib : (↥(rt.Rset Uset) → W) → Finset (rt.Sample W) := fun f =>
    rt.eventW D hU f ∩
      rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        rstar (rt.oneBoundaryInner hbound hadm) G uI f
  have hZ : rt.eventZ Uset yI.1 z0 = Finset.univ :=
    rt.eventZ_eq_univ_of_card_one hbound yI hyB z0
  have hsub : E ⊆ I.biUnion Fib := by
    intro ω hω
    dsimp only [E] at hω
    simp only [oneBoundaryEligibleEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at hω
    obtain ⟨hInj, φ, hφG, href, hrootAvoid, i, hiElig, hhead⟩ := hω
    let f := rt.localW Uset ω
    have hfI : f ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hInj
    refine Finset.mem_biUnion.mpr ⟨f, hfI, ?_⟩
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · rw [rt.eventW_eq_localW D hU f]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    · simp only [oneBoundaryEligibleFiberEvent, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨ω.1 uI, rfl, ?_⟩
      unfold eligibleHeadSet
      apply Finset.mem_biUnion.mpr
      refine ⟨φ, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨hφG, href, ?_⟩
        have h := hrootAvoid
        change Disjoint (rt.oneBoundaryVroot hbound hadm φ)
          (Finset.univ.image (rt.localW Uset ω))
        exact h
      · apply Finset.mem_image.mpr
        refine ⟨i, ?_, ?_⟩
        · simpa [f] using hiElig
        · simpa [f] using hhead.symm
  have hprobSub : p.prob E ≤ p.prob (I.biUnion Fib) := p.prob_mono hsub
  have hbi := prob_biUnion_le p I Fib
  have hterm : ∀ f ∈ I, p.prob (Fib f) ≤
      p.prob (rt.eventW D hU f) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) := by
    intro f hfI
    have hf_inj : Function.Injective f := by
      simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hfI
    have hUI : Uset ⊆ rt.I := rt.component_subset_I hU
    have hgroupElig : ∀ φ ∈ G,
        Disjoint (rt.oneBoundaryVroot hbound hadm φ) (rt.oneBoundaryFroot f) →
        (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).card ≤ k - 1 := by
      intro φ hφG hrootAvoid
      exact rt.eligible_card_le hbound hadm hUI B hpos hE D hDI Kfun h δ τ c0 hphase
        hU yI hyB z0 f φ hk hf_inj hrootAvoid (hvalid.1 φ hφG) (hφ_colG φ hφG) hM hnoCopy
    have hcond := rt.condProb_oneBoundaryEligibleFiber_le hbound hadm B hpos hE D Kfun h
      hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA τ z0 rstar G hvalid hK
      hyadj f z0 hgroupElig
    have hcond' : condProb p (rt.eventW D hU f)
        (rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
          rstar (rt.oneBoundaryInner hbound hadm) G uI f) ≤
          ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
      simpa [hZ, p] using hcond
    have hprob := prob_inter_eq_prob_mul_condProb p (rt.eventW D hU f)
      (rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
        rstar (rt.oneBoundaryInner hbound hadm) G uI f)
    calc
      p.prob (Fib f)
          = p.prob (rt.eventW D hU f) *
              condProb p (rt.eventW D hU f)
                (rt.oneBoundaryEligibleFiberEvent hbound hadm B hpos hE D Kfun h hU yI
                  hyB τ z0 rstar (rt.oneBoundaryInner hbound hadm) G uI f) := hprob
      _ ≤ p.prob (rt.eventW D hU f) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hcond' (p.prob_nonneg _)
  have hsum_le : ∑ f ∈ I, p.prob (Fib f) ≤
      ∑ f ∈ I, p.prob (rt.eventW D hU f) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) :=
    Finset.sum_le_sum hterm
  have hfac : ∑ f ∈ I, p.prob (rt.eventW D hU f) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) =
      (∑ f ∈ I, p.prob (rt.eventW D hU f)) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) := by
    rw [Finset.sum_mul]
  have hsumAll : ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) ≤ 1 := by
    have hfiber := LeafCondition.prob_eq_sum_prob_fiber p Finset.univ
      (fun ω : rt.Sample W => rt.localW Uset ω)
    have hEq : ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) =
        ∑ f : ↥(rt.Rset Uset) → W,
          p.prob (Finset.univ ∩ Finset.univ.filter (fun ω : rt.Sample W =>
            rt.localW Uset ω = f)) := by
      apply Finset.sum_congr rfl
      intro f _
      congr 1
      rw [rt.eventW_eq_localW D hU f]
      ext ω
      simp
    rw [hEq, ← hfiber, p.prob_univ]
  have hsumI : ∑ f ∈ I, p.prob (rt.eventW D hU f) ≤ 1 := by
    have hle : ∑ f ∈ I, p.prob (rt.eventW D hU f) ≤
        ∑ f : ↥(rt.Rset Uset) → W, p.prob (rt.eventW D hU f) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun f _ _ => p.prob_nonneg _)
    linarith
  have hc : 0 ≤ ((k - 1 : ℕ) : ℝ) / (K : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (by exact_mod_cast hK : 0 < (K : ℝ)))
  calc
    p.prob E ≤ p.prob (I.biUnion Fib) := hprobSub
    _ ≤ ∑ f ∈ I, p.prob (Fib f) := hbi
    _ ≤ ∑ f ∈ I, p.prob (rt.eventW D hU f) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) := hsum_le
    _ = (∑ f ∈ I, p.prob (rt.eventW D hU f)) * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) := hfac
    _ ≤ 1 * (((k - 1 : ℕ) : ℝ) / (K : ℝ)) := by
      apply mul_le_mul_of_nonneg_right hsumI hc
    _ = ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by ring

set_option maxHeartbeats 1000000 in
/-- The unregistered event probability is at most `2γ`. -/
lemma oneBoundaryUnregisteredEvent_prob_le {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (uI yI : ↥rt.I) (huy : rt.G.Adj uI.1 yI.1)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (γ : ℝ)
    (hcard : (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar
        (rt.oneBoundaryInner hbound hadm) G).card : ℝ) ≤ γ * (B.n : ℝ) * B.avgDegree) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryUnregisteredEvent hbound hadm B rstar
          (rt.oneBoundaryInner hbound hadm) G uI yI) ≤ 2 * γ := by
  simpa [oneBoundaryUnregisteredEvent] using
    rt.phaseLaw_prob_unregistered_le_of_card hbound hadm B hpos hE D Kfun uI yI huy G rstar
      (rt.oneBoundaryInner hbound hadm) γ hcard

set_option maxHeartbeats 1000000 in
/-- The positive-weight part of the good event is contained in the union of the
unregistered, root-collision, `V`-collision and eligible events. -/
lemma oneBoundaryWeightedGoodEvent_subset_badEvent {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (huy : rt.G.Adj uI.1 yI.1)
    (hcol_u : rt.colour uI.1 = (rt.oneBoundarySmallTree hbound hadm).colour rstar.1) :
    rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0 ∩
        (Finset.univ.filter (fun ω : rt.Sample W => 0 < rt.localWeight h hU ω) ∩
          Finset.univ.filter (fun ω : rt.Sample W =>
            0 < (rt.innerPhaseLaw B hpos hE D Kfun).mass ω))
      ⊆
        rt.oneBoundaryUnregisteredEvent hbound hadm B rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI ∪
          rt.oneBoundaryRootCollisionEvent hbound hadm rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI ∪
          rt.oneBoundaryVCollisionEvent hbound hadm rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI ∪
          rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
            rstar (rt.oneBoundaryInner hbound hadm) G uI := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  intro ω hω
  rcases Finset.mem_inter.mp hω with ⟨hGood, hRest⟩
  rcases Finset.mem_inter.mp hRest with ⟨hWposMem, hMassPosMem⟩
  have hGoodPair : rt.OneBoundaryGoodPair B hpos hE D Kfun h hU yI hyB τ z0
      (rt.localW Uset ω) (ω.1 yI) := by
    simpa only [oneBoundaryGoodEvent, Finset.mem_filter, Finset.mem_univ, true_and]
      using hGood
  have hWpos : 0 < rt.localWeight h hU ω := (Finset.mem_filter.mp hWposMem).2
  have hMassPos : 0 < (rt.innerPhaseLaw B hpos hE D Kfun).mass ω :=
    (Finset.mem_filter.mp hMassPosMem).2
  have hclass := rt.innerPhaseLaw_mass_pos_classHom B hpos hE D Kfun hMassPos
  have hxy : B.G.Adj (ω.1 uI) (ω.1 yI) := hclass.2 huy
  have hcol_a : B.colour (ω.1 uI) = rt.colour uI.1 := hclass.1 uI
  have hca : B.colour (ω.1 uI) = st.colour rstar.1 := by rw [hcol_a, hcol_u]
  have hor : (ω.1 uI, ω.1 yI) ∈ orientedHostEdges B (st.colour rstar.1) := by
    simp only [orientedHostEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxy, hca⟩
  by_cases hunreg : (ω.1 uI, ω.1 yI) ∈
      st.unregisteredEdges B K rstar (rt.oneBoundaryInner hbound hadm) G
  · have hmem : ω ∈ rt.oneBoundaryUnregisteredEvent hbound hadm B rstar
        (rt.oneBoundaryInner hbound hadm) G uI yI := by
      simp only [oneBoundaryUnregisteredEvent, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact hunreg
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hmem))
  · have hreg : (ω.1 uI, ω.1 yI) ∈
        st.registeredEdges K rstar (rt.oneBoundaryInner hbound hadm) G := by
      by_contra hnotreg
      exact hunreg (Finset.mem_sdiff.mpr ⟨hor, hnotreg⟩)
    unfold LeafRootedTree.registeredEdges at hreg
    obtain ⟨φ, hφG, hφedge⟩ := Finset.mem_biUnion.mp hreg
    unfold LeafRootedTree.groupRefEdges at hφedge
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hφedge
    have href : st.refImage K rstar φ = ω.1 uI := (Prod.mk.inj hi).1
    have hhead : φ (Sum.inr (i, rt.oneBoundaryInner hbound hadm)) = ω.1 yI :=
      (Prod.mk.inj hi).2
    by_cases hroot : (st.nonRefRoots K rstar φ ∩
        Finset.univ.image (rt.localW Uset ω)).Nonempty
    · have hmem : ω ∈ rt.oneBoundaryRootCollisionEvent hbound hadm rstar
          (rt.oneBoundaryInner hbound hadm) G uI yI := by
        simp only [oneBoundaryRootCollisionEvent, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨φ, hφG, href, hroot, i, hhead.symm⟩
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hmem))
    · have hloc : rt.IsLocalEmbedding B (rt.localX hU ω) (rt.localW Uset ω)
          (rt.localB Uset ω) :=
        (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
          (rt.localB Uset ω)).2.2 hWpos
      have hXu : rt.localX hU ω ⟨uI.1, huU⟩ = ω.1 uI := by
        change ω.1 ⟨uI.1, rt.component_subset_I hU huU⟩ = ω.1 uI
        exact congrArg ω.1 (Subtype.ext rfl)
      have haF : ω.1 uI ∉ Finset.univ.image (rt.localW Uset ω) := by
        intro ha
        obtain ⟨r, _, hrf⟩ := Finset.mem_image.mp ha
        have hne := (LeafRootedTree.IsLocalEmbedding.inner_ne_root rt hloc)
          ⟨uI.1, huU⟩ r
        rw [hXu] at hne
        exact hne hrf.symm
      have hno : ∀ x, x ∈ st.nonRefRoots K rstar φ →
          x ∉ Finset.univ.image (rt.localW Uset ω) := by
        intro x hx hxF
        exact hroot ⟨x, Finset.mem_inter.mpr ⟨hx, hxF⟩⟩
      have hVroot : Disjoint (rt.oneBoundaryVroot hbound hadm φ)
          (Finset.univ.image (rt.localW Uset ω)) := by
        rw [Finset.disjoint_left]
        intro x hxV hxF
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxV
        by_cases hr : r = rstar
        · subst r
          exact haF (by rw [← href]; exact hxF)
        · have hxNon : φ (Sum.inl r) ∈ st.nonRefRoots K rstar φ := by
            unfold LeafRootedTree.nonRefRoots
            apply Finset.mem_image.mpr
            refine ⟨r, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hr
          exact hno _ hxNon hxF
      by_cases hbad : i ∈ st.interiorBadIndices K φ
          (Finset.univ.image (rt.localW Uset ω))
      · have hmem : ω ∈ rt.oneBoundaryVCollisionEvent hbound hadm rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI := by
          simp only [oneBoundaryVCollisionEvent, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨φ, hφG, href, i, hbad, hhead.symm⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inr hmem)
      · have hVavoid : Disjoint (rt.oneBoundaryCopyVimg hbound hadm φ i)
            (Finset.univ.image (rt.localW Uset ω)) := by
          rw [Finset.disjoint_left]
          intro x hxImg hxF
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxImg
          have hiBad : i ∈ st.interiorBadIndices K φ
              (Finset.univ.image (rt.localW Uset ω)) := by
            unfold LeafRootedTree.interiorBadIndices
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨v, hxF⟩
          exact hbad hiBad
        have hElig : i ∈ OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU
            yI hyB τ z0 (rt.localW Uset ω) φ := by
          unfold OneBoundaryEligibleSet OneBoundaryEligible
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hVavoid⟩
          rw [hhead]
          exact hGoodPair
        have hmem : ω ∈ rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU
            yI hyB τ z0 rstar (rt.oneBoundaryInner hbound hadm) G uI := by
          simp only [oneBoundaryEligibleEvent, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨hGoodPair.1, φ, hφG, href, hVroot, i, hElig, hhead.symm⟩
        simp only [Finset.mem_union]
        exact Or.inr hmem

set_option maxHeartbeats 1000000 in
/-- The probability of the positive-weight good event is at most the sum of the
probabilities of the four bad events. -/
lemma oneBoundaryWeightedGoodEvent_prob_le_union {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (uI : ↥rt.I) (huU : uI.1 ∈ Uset) (huy : rt.G.Adj uI.1 yI.1)
    (hcol_u : rt.colour uI.1 = (rt.oneBoundarySmallTree hbound hadm).colour rstar.1) :
    (rt.innerPhaseLaw B hpos hE D Kfun).prob
        (rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0 ∩
          Finset.univ.filter (fun ω : rt.Sample W => 0 < rt.localWeight h hU ω))
      ≤
        (rt.innerPhaseLaw B hpos hE D Kfun).prob
            (rt.oneBoundaryUnregisteredEvent hbound hadm B rstar
              (rt.oneBoundaryInner hbound hadm) G uI yI) +
          (rt.innerPhaseLaw B hpos hE D Kfun).prob
            (rt.oneBoundaryRootCollisionEvent hbound hadm rstar
              (rt.oneBoundaryInner hbound hadm) G uI yI) +
          (rt.innerPhaseLaw B hpos hE D Kfun).prob
            (rt.oneBoundaryVCollisionEvent hbound hadm rstar
              (rt.oneBoundaryInner hbound hadm) G uI yI) +
          (rt.innerPhaseLaw B hpos hE D Kfun).prob
            (rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
              rstar (rt.oneBoundaryInner hbound hadm) G uI) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  let ySt := rt.oneBoundaryInner hbound hadm
  let Good := rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0
  let Wpos : Finset (rt.Sample W) :=
    Finset.univ.filter (fun ω : rt.Sample W => 0 < rt.localWeight h hU ω)
  let Pos : Finset (rt.Sample W) := Finset.univ.filter (fun ω : rt.Sample W => 0 < p.mass ω)
  let U := rt.oneBoundaryUnregisteredEvent hbound hadm B rstar ySt G uI yI
  let R := rt.oneBoundaryRootCollisionEvent hbound hadm rstar ySt G uI yI
  let V := rt.oneBoundaryVCollisionEvent hbound hadm rstar ySt G uI yI
  let E := rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU yI hyB τ z0
    rstar ySt G uI
  let Bad : Finset (rt.Sample W) := ((U ∪ R) ∪ V) ∪ E
  have hprobPos : p.prob (Good ∩ Wpos) = p.prob ((Good ∩ Wpos) ∩ Pos) :=
    prob_eq_prob_posMass p (Good ∩ Wpos)
  have hsub : (Good ∩ Wpos) ∩ Pos ⊆ Bad := by
    rw [Finset.inter_assoc]
    exact rt.oneBoundaryWeightedGoodEvent_subset_badEvent hbound hadm B hpos hE D hDI
      Kfun h δ τ c0 hphase hU yI hyB z0 rstar G uI huU huy hcol_u
  have hmono : p.prob ((Good ∩ Wpos) ∩ Pos) ≤ p.prob Bad := p.prob_mono hsub
  have h1 : p.prob Bad ≤ p.prob ((U ∪ R) ∪ V) + p.prob E := prob_union_le p _ _
  have h2 : p.prob ((U ∪ R) ∪ V) ≤ p.prob (U ∪ R) + p.prob V := prob_union_le p _ _
  have h3 : p.prob (U ∪ R) ≤ p.prob U + p.prob R := prob_union_le p _ _
  calc
    p.prob (Good ∩ Wpos)
        = p.prob ((Good ∩ Wpos) ∩ Pos) := hprobPos
    _ ≤ p.prob Bad := hmono
    _ ≤ p.prob ((U ∪ R) ∪ V) + p.prob E := h1
    _ ≤ (p.prob (U ∪ R) + p.prob V) + p.prob E := by linarith
    _ ≤ (p.prob U + p.prob R) + p.prob V + p.prob E := by linarith

set_option maxHeartbeats 1000000 in
/-- The arithmetic parameter choice for the one-boundary contradiction. -/
lemma exists_oneBoundaryParameters (τ c0 κ : ℝ) (hτ : 0 < τ) (hc0 : 0 < c0)
    (hκ : 0 < κ) (R V k : ℕ) :
    ∃ (ε : ℝ) (K : ℕ) (γ : ℝ), 0 < ε ∧ 0 < K ∧ 0 < γ ∧
      2 * γ + (R : ℝ) * ε * κ + ((V : ℝ) * (R : ℝ)) / (K : ℝ) +
        ((k - 1 : ℕ) : ℝ) / (K : ℝ) < τ * c0 := by
  classical
  have hτc : 0 < τ * c0 := mul_pos hτ hc0
  let A : ℝ := (R : ℝ) * κ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let ε : ℝ := τ * c0 / (8 * (A + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hAε : A * ε < τ * c0 / 4 := by
    dsimp [ε]
    have hden : 0 < 8 * (A + 1) := by positivity
    rw [show A * (τ * c0 / (8 * (A + 1))) =
        (A * (τ * c0)) / (8 * (A + 1)) by ring]
    rw [div_lt_iff₀ hden]
    nlinarith [hA, hτc]
  let B : ℝ := (V : ℝ) * (R : ℝ) + ((k - 1 : ℕ) : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K : ℕ := max 1 (Nat.ceil (4 * B / (τ * c0)) + 1)
  have hK : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_lt : 4 * B / (τ * c0) < (K : ℝ) := by
    have hKge : ((Nat.ceil (4 * B / (τ * c0)) + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      dsimp [K]
      exact_mod_cast le_max_right 1 (Nat.ceil (4 * B / (τ * c0)) + 1)
    have hceil_lt : (Nat.ceil (4 * B / (τ * c0)) : ℝ) < (K : ℝ) := by
      have h := hKge
      push_cast at h
      linarith
    exact lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hBK : B / (K : ℝ) < τ * c0 / 4 := by
    have h4' : 4 * B < (K : ℝ) * (τ * c0) := by
      exact (div_lt_iff₀ hτc).mp hx_lt
    have hBK' : B < (K : ℝ) * (τ * c0 / 4) := by nlinarith
    rw [div_lt_iff₀ hKpos]
    nlinarith [hBK']
  let γ : ℝ := τ * c0 / 8
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨ε, K, γ, hε, hK, hγ, ?_⟩
  have hsplit : ((V : ℝ) * (R : ℝ)) / (K : ℝ) + ((k - 1 : ℕ) : ℝ) / (K : ℝ) =
      B / (K : ℝ) := by
    dsimp [B]
    ring
  have h2γ : 2 * γ = τ * c0 / 4 := by dsimp [γ]; ring
  have hRε : (R : ℝ) * ε * κ = A * ε := by dsimp [A]; ring
  have hlin : 2 * γ + (R : ℝ) * ε * κ + ((V : ℝ) * (R : ℝ)) / (K : ℝ) +
        ((k - 1 : ℕ) : ℝ) / (K : ℝ) =
      2 * γ + (R : ℝ) * ε * κ + B / (K : ℝ) := by
    rw [← hsplit]
    ring
  rw [hlin, h2γ, hRε]
  linarith [hAε, hBK, hτc]

set_option maxHeartbeats 1000000 in
/-- The complete one-boundary accepted-mass upper bound. -/
lemma oneBoundaryAcceptedMass_le_bound {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar
      (rt.oneBoundaryInner hbound hadm) G)
    (hK : 0 < K)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1
      (rt.oneBoundaryInner hbound hadm).1)
    (ε κ : ℝ) (hε : 0 ≤ ε) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (hload : (rt.oneBoundarySmallTree hbound hadm).LoadBound B K rstar ε G)
    (hcol_u : rt.colour uI.1 = (rt.oneBoundarySmallTree hbound hadm).colour rstar.1)
    (hk : 0 < k)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B)
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (hφ_colG : ∀ φ ∈ G, ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (γ : ℝ)
    (hcard : (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar
        (rt.oneBoundaryInner hbound hadm) G).card : ℝ) ≤ γ * (B.n : ℝ) * B.avgDegree) :
    rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0 ≤
      2 * γ + ((rt.Rset Uset).card : ℝ) * ε * κ +
        ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) +
        ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D Kfun
  have h1 := rt.oneBoundaryAcceptedMass_le_weightedGoodEvent B hpos hE D hDI Kfun
    h δ τ c0 hphase hU yI hyB z0
  have h2 := rt.oneBoundaryWeightedGoodEvent_prob_le_union hbound hadm B hpos hE D hDI
    Kfun h δ τ c0 hphase hU yI hyB z0 rstar G uI huU huy hcol_u
  have hUn := rt.oneBoundaryUnregisteredEvent_prob_le hbound hadm B hpos hE D Kfun
    uI yI huy rstar G γ hcard
  have hR := rt.oneBoundaryRootCollisionEvent_prob_le hbound hadm B hpos hE D Kfun hU
    uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar
    (rt.oneBoundaryInner hbound hadm) G hvalid ε κ hload hyadj hε hκ hd hdeg z0
  have hV := rt.oneBoundaryVCollisionEvent_prob_le hbound hadm B hpos hE D Kfun hU
    uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar
    (rt.oneBoundaryInner hbound hadm) G hvalid hK hyadj z0
  have hEl := rt.oneBoundaryEligibleEvent_prob_le hbound hadm B hpos hE D hDI Kfun
    h δ τ c0 hphase hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar G
    hvalid hK hyadj hk hnoCopy hM hφ_colG z0
  calc
    rt.oneBoundaryAcceptedMass B hpos hE D Kfun h hU yI hyB τ z0
        ≤ p.prob (rt.oneBoundaryGoodEvent B hpos hE D Kfun h hU yI hyB τ z0 ∩
            Finset.univ.filter (fun ω : rt.Sample W => 0 < rt.localWeight h hU ω)) := h1
    _ ≤ p.prob (rt.oneBoundaryUnregisteredEvent hbound hadm B rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI) +
          p.prob (rt.oneBoundaryRootCollisionEvent hbound hadm rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI) +
          p.prob (rt.oneBoundaryVCollisionEvent hbound hadm rstar
            (rt.oneBoundaryInner hbound hadm) G uI yI) +
          p.prob (rt.oneBoundaryEligibleEvent hbound hadm B hpos hE D Kfun h hU yI hyB
            τ z0 rstar (rt.oneBoundaryInner hbound hadm) G uI) := h2
    _ ≤ 2 * γ + ((rt.Rset Uset).card : ℝ) * ε * κ +
          ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
            ((rt.Rset Uset).card : ℝ)) / (K : ℝ) +
          ((k - 1 : ℕ) : ℝ) / (K : ℝ) := by
        linarith [hUn, hR, hV, hEl]

set_option maxHeartbeats 1000000 in
/-- The parameter condition contradicting the one-boundary lower and upper
bounds. -/
lemma oneBoundary_contradiction_of_params {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (A : Finset ↥rt.I) (huA : uI ∉ A) (hyA : yI ∈ A)
    (hH1 : ((innerGraph rt).induce (insert uI (A : Set ↥rt.I))).IsTree)
    (hH2 : ((innerGraph rt).induce (↑(Finset.univ \ A) : Set ↥rt.I)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert uI A : Finset ↥rt.I),
      ¬ (innerGraph rt).Adj a b)
    (hUA : ∀ z (hz : z ∈ Uset),
      (⟨z, rt.component_subset_I hU hz⟩ : ↥rt.I) ∉ A)
    (hBA : ∀ z (hz : z ∈ rt.Bset Uset), z ≠ yI.1 →
      (⟨z, rt.Bset_subset_I Uset hz⟩ : ↥rt.I) ∉ A)
    (rstar : (rt.oneBoundarySmallTree hbound hadm).Root)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (hvalid : (rt.oneBoundarySmallTree hbound hadm).RegistrationValid B K rstar
      (rt.oneBoundaryInner hbound hadm) G)
    (hK : 0 < K)
    (hyadj : (rt.oneBoundarySmallTree hbound hadm).G.Adj rstar.1
      (rt.oneBoundaryInner hbound hadm).1)
    (ε κ : ℝ) (hε : 0 ≤ ε) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (hload : (rt.oneBoundarySmallTree hbound hadm).LoadBound B K rstar ε G)
    (hcol_u : rt.colour uI.1 = (rt.oneBoundarySmallTree hbound hadm).colour rstar.1)
    (hk : 0 < k)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B)
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (hφ_colG : ∀ φ ∈ G, ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (γ : ℝ)
    (hcard : (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K rstar
        (rt.oneBoundaryInner hbound hadm) G).card : ℝ) ≤ γ * (B.n : ℝ) * B.avgDegree)
    (hlt : 2 * γ + ((rt.Rset Uset).card : ℝ) * ε * κ +
        ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) +
        ((k - 1 : ℕ) : ℝ) / (K : ℝ) < τ * c0) :
    False := by
  have hge := rt.oneBoundaryAcceptedMass_ge B hpos hE D hDI Kfun h δ τ c0 hphase hU
    yI hyB hbound z0
  have hle := rt.oneBoundaryAcceptedMass_le_bound hbound hadm B hpos hE D hDI Kfun
    h δ τ c0 hphase hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar G
    hvalid hK hyadj ε κ hε hκ hd hdeg hload hcol_u hk hnoCopy hM hφ_colG z0 γ hcard
  linarith

set_option maxHeartbeats 1000000 in
/-- The one-boundary phase contradiction: at a fixed host with a phase and a
maximal good registration of the one-boundary smaller tree, the parameter
condition gives `False`. -/
theorem oneBoundary_phase_contradiction {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W))
    (ε κ : ℝ)
    (hG : (rt.oneBoundarySmallTree hbound hadm).IsMaximalGood B K
      (rt.oneBoundaryReferenceRoot hbound hadm) (rt.oneBoundaryInner hbound hadm) ε G)
    (hK : 0 < K)
    (hε : 0 ≤ ε) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (hk : 0 < k)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B)
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (γ : ℝ)
    (hcard : (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K
        (rt.oneBoundaryReferenceRoot hbound hadm) (rt.oneBoundaryInner hbound hadm) G).card : ℝ)
        ≤ γ * (B.n : ℝ) * B.avgDegree)
    (hlt : 2 * γ + ((rt.Rset Uset).card : ℝ) * ε * κ +
        ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) +
        ((k - 1 : ℕ) : ℝ) / (K : ℝ) < τ * c0) :
    False := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let rstar := rt.oneBoundaryReferenceRoot hbound hadm
  let ySt := rt.oneBoundaryInner hbound hadm
  obtain ⟨uI, huU, A, huy, huA, hyA, hH1, hH2, hnoCross, hUA, hBA⟩ :=
    rt.exists_oneBoundaryInterface hU yI hyB
  have hhyadj : st.G.Adj rstar.1 ySt.1 :=
    rt.oneBoundaryReferenceRoot_adj hbound hadm
  have hvalid : st.RegistrationValid B K rstar ySt G := hG.1.1
  have hload : st.LoadBound B K rstar ε G := hG.1.2
  have hcol_u : rt.colour uI.1 = st.colour rstar.1 :=
    rt.oneBoundary_adjacent_colour hbound hadm yI hyB uI.1 huy
  have hφ_colG : ∀ φ ∈ G,
      ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
        B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x) := by
    intro φ hφG x
    exact rt.oneBoundary_classCopy_colour B hbound hadm (hvalid.1 φ hφG) x
  exact rt.oneBoundary_contradiction_of_params hbound hadm B hpos hE D hDI Kfun h
    δ τ c0 hphase hU uI yI huU hyB huy A huA hyA hH1 hH2 hnoCross hUA hBA rstar G
    hvalid hK hhyadj ε κ hε hκ hd hdeg hload hcol_u hk hnoCopy hM hφ_colG z0 γ hcard hlt

set_option maxHeartbeats 1000000 in
/-- The one-boundary phase contradiction with the maximal good registration
constructed internally, taking the unregistered-edge bound as a hypothesis for
every maximal good registration. -/
theorem oneBoundary_phase_contradiction_of_maximal {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (ε κ : ℝ) (hε : 0 < ε) (hK : 0 < K) (hκ : 0 < κ) (hd : 0 < B.avgDegree)
    (hdeg : ∀ x : W, B.avgDegree / κ ≤ (deg B.G x : ℝ))
    (hk : 0 < k)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B)
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (γ : ℝ)
    (hunreg : ∀ G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W),
      (rt.oneBoundarySmallTree hbound hadm).IsMaximalGood B K
        (rt.oneBoundaryReferenceRoot hbound hadm) (rt.oneBoundaryInner hbound hadm) ε G →
        (((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges B K
          (rt.oneBoundaryReferenceRoot hbound hadm) (rt.oneBoundaryInner hbound hadm) G).card : ℝ)
          ≤ γ * (B.n : ℝ) * B.avgDegree)
    (hlt : 2 * γ + ((rt.Rset Uset).card : ℝ) * ε * κ +
        ((Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner : ℝ) *
          ((rt.Rset Uset).card : ℝ)) / (K : ℝ) +
        ((k - 1 : ℕ) : ℝ) / (K : ℝ) < τ * c0) :
    False := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let rstar := rt.oneBoundaryReferenceRoot hbound hadm
  let ySt := rt.oneBoundaryInner hbound hadm
  obtain ⟨G, hG⟩ := st.exists_maximal_good B K rstar ySt (ε := ε) (le_of_lt hε)
  have hcard : (((st.unregisteredEdges B K rstar ySt G).card : ℝ) ≤
      γ * (B.n : ℝ) * B.avgDegree) := hunreg G hG
  exact rt.oneBoundary_phase_contradiction hbound hadm B hpos hE D hDI Kfun h δ τ c0
    hphase hU yI hyB G ε κ hG (hK := hK) (le_of_lt hε) hκ hd hdeg hk hnoCopy hM z0 γ hcard hlt

end LeafRootedTree

end LeafCondition
