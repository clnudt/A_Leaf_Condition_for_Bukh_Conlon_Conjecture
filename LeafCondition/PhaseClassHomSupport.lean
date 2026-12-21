import LeafCondition.PhaseCollisionBounds
import Mathlib

/-!
# Support conditions for class-preserving homomorphisms

On the accepted mass the inner map is a class-preserving homomorphism, and
every accepted old component is locally embedded.  These lemmas extract those
consequences from positivity of the relevant weights.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

lemma FinProb.pi_mass_pos_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : ∀ i, FinProb (X i)) (g : ∀ i, X i) (i : ι)
    (h : 0 < (FinProb.pi p).mass g) :
    0 < (p i).mass (g i) := by
  classical
  rw [FinProb.pi_apply] at h
  by_contra hnot
  have hnonneg : 0 ≤ (p i).mass (g i) := (p i).nonneg (g i)
  have hzero : (p i).mass (g i) = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  have hprod : (∏ j, (p j).mass (g j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  rw [hprod] at h
  exact lt_irrefl _ h

lemma hostStep_mass_pos_adj {B : BipartiteHost U}
    (hpos : ∀ v : U, 0 < deg B.G v) {a b : U}
    (h : 0 < (LeafCondition.hostStep B hpos a).mass b) :
    B.G.Adj a b := by
  classical
  rw [LeafCondition.hostStep_apply] at h
  by_contra hnot
  simp [hnot] at h

lemma exists_pos_of_condExpect_pos {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (E : Finset α) {f : α → ℝ}
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (h : 0 < p.condExpect E f) :
    ∃ ω ∈ E, 0 < p.mass ω ∧ 0 < f ω := by
  classical
  have hsum_nonneg : 0 ≤ ∑ ω ∈ E, p.mass ω * f ω :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (p.nonneg ω) (hf_nonneg ω))
  have hsum_pos : 0 < ∑ ω ∈ E, p.mass ω * f ω := by
    by_contra hnot
    have hsum_zero : (∑ ω ∈ E, p.mass ω * f ω) = 0 :=
      le_antisymm (le_of_not_gt hnot) hsum_nonneg
    change 0 < (∑ ω ∈ E, p.mass ω * f ω) / p.prob E at h
    rw [hsum_zero, zero_div] at h
    exact lt_irrefl _ h
  by_contra hnone
  have hno_prod : ¬ ∃ ω ∈ E, 0 < p.mass ω * f ω := by
    intro ⟨ω, hωE, hprod⟩
    have hpmass : 0 < p.mass ω := by
      by_contra hle
      have hp0 : p.mass ω = 0 := le_antisymm (le_of_not_gt hle) (p.nonneg ω)
      rw [hp0, zero_mul] at hprod
      exact lt_irrefl _ hprod
    have hfpos : 0 < f ω := by
      by_contra hle
      have hf0 : f ω = 0 := le_antisymm (le_of_not_gt hle) (hf_nonneg ω)
      rw [hf0, mul_zero] at hprod
      exact lt_irrefl _ hprod
    exact hnone ⟨ω, hωE, hpmass, hfpos⟩
  have hall_le : ∀ ω ∈ E, p.mass ω * f ω ≤ 0 := by
    intro ω hωE
    exact le_of_not_gt (fun hprod => hno_prod ⟨ω, hωE, hprod⟩)
  have hsum_nonpos : (∑ ω ∈ E, p.mass ω * f ω) ≤ 0 := Finset.sum_nonpos hall_le
  linarith

lemma pos_of_mul_pos {x y : ℝ} (h : 0 < x * y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x ∧ 0 < y := by
  constructor
  · by_contra hle
    have hx0 : x = 0 := le_antisymm (le_of_not_gt hle) hx
    rw [hx0, zero_mul] at h
    exact lt_irrefl _ h
  · by_contra hle
    have hy0 : y = 0 := le_antisymm (le_of_not_gt hle) hy
    rw [hy0, mul_zero] at h
    exact lt_irrefl _ h

lemma colour_eq_of_ne_bool {c1 c2 c3 : Bool} (h1 : c1 ≠ c2) (h3 : c3 ≠ c2) :
    c1 = c3 := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp_all

lemma FinProb.bind_mass_pos {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (K : α → FinProb β) (b : β)
    (h : 0 < (p.bind K).mass b) :
    ∃ a, 0 < p.mass a ∧ 0 < (K a).mass b := by
  classical
  rw [FinProb.bind_apply] at h
  by_contra hnone
  have hall_le : ∀ a, p.mass a * (K a).mass b ≤ 0 := by
    intro a
    have hnot : ¬ (0 < p.mass a ∧ 0 < (K a).mass b) := by
      intro hboth
      exact hnone ⟨a, hboth.1, hboth.2⟩
    by_cases hpa : 0 < p.mass a
    · have hk0 : (K a).mass b = 0 := by
        have hle : (K a).mass b ≤ 0 := by
          by_contra hk
          exact hnot ⟨hpa, lt_of_not_ge hk⟩
        exact le_antisymm hle (FinProb.mass_nonneg (K a) b)
      rw [hk0, mul_zero]
    · have hp0 : p.mass a = 0 := le_antisymm (le_of_not_gt hpa) (p.nonneg a)
      rw [hp0, zero_mul]
  have hsum_nonpos : (∑ a, p.mass a * (K a).mass b) ≤ 0 := by
    apply Finset.sum_nonpos
    intro a _
    exact hall_le a
  linarith

lemma FinProb.map_mass_pos {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (f : α → β) (b : β)
    (h : 0 < (p.map f).mass b) :
    ∃ a, f a = b ∧ 0 < p.mass a := by
  classical
  rw [FinProb.map_apply] at h
  by_contra hnone
  have hall_le : ∀ a, (if f a = b then p.mass a else 0) ≤ 0 := by
    intro a
    by_cases hfa : f a = b
    · have hnot : ¬ 0 < p.mass a := by
        intro hp
        exact hnone ⟨a, hfa, hp⟩
      have hzero : p.mass a = 0 := le_antisymm (le_of_not_gt hnot) (p.nonneg a)
      simp [hfa, hzero]
    · simp [hfa]
  have hsum_nonpos : (∑ a, (if f a = b then p.mass a else 0)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro a _
    exact hall_le a
  linarith

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma rootParent_adj (r : ↥rt.R) : rt.G.Adj r.1 (rt.rootParent r).1 :=
  (rt.exists_unique_root_nbr r.2).choose_spec.1

lemma localX_eq_innerFunEquiv_snd {D : Finset V} {hDI : D ⊆ rt.I}
    (J : ↥(rt.components D)) (ω : rt.Sample U) :
    rt.localX J.2 ω = (rt.innerFunEquiv (U := U) D hDI ω.1).2 J := by
  funext z
  rw [rt.innerFunEquiv_snd]
  rfl

lemma localTest_pos_isLocalEmbedding {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (J : ↥(rt.components D)) (zJ : ↥J.1 → U)
    (hpos : 0 < rt.localTest h D hDI l J zJ) :
    rt.IsLocalEmbedding B zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J) :=
  (hsupp J.1 J.2 zJ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).2.2 hpos

lemma localTest_pos_of_acceptanceProduct_pos {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (ω : rt.Sample U)
    (J : ↥(rt.components D))
    (hacc : 0 < rt.acceptanceProduct B hpos D hDI K h l ω) :
    0 < rt.localTest h D hDI l J
      ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) := by
  classical
  have hprod_def : rt.acceptanceProduct B hpos D hDI K h l ω =
      (∏ J : ↥(rt.components D),
        rt.localTest h D hDI l J
          ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) := rfl
  rw [hprod_def] at hacc
  by_contra hnot
  have hnonneg : 0 ≤ rt.localTest h D hDI l J
      ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) :=
    (hsupp J.1 J.2 _ (rt.lRootJ D hDI l J) (rt.lLocalB D hDI l J)).1
  have hzero : rt.localTest h D hDI l J
      ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J) = 0 :=
    le_antisymm (le_of_not_gt hnot) hnonneg
  have hprod : (∏ J : ↥(rt.components D),
      rt.localTest h D hDI l J
        ((rt.innerFunEquiv (U := U) D hDI ω.1).2 J)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ J) hzero
  rw [hprod] at hacc
  exact lt_irrefl _ hacc

lemma acceptanceProduct_pos_localEmbedding {D : Finset V} {hDI : D ⊆ rt.I}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (hsupp : rt.phaseSupport B D h)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U) (ω : rt.Sample U)
    (hω : ω ∈ rt.phaseFiber D hDI l) (J : ↥(rt.components D))
    (hacc : 0 < rt.acceptanceProduct B hpos D hDI K h l ω) :
    rt.IsLocalEmbedding B (rt.localX J.2 ω) (rt.localW J.1 ω)
      (rt.localB J.1 ω) := by
  have htest := rt.localTest_pos_of_acceptanceProduct_pos (D := D) (hDI := hDI)
    B hpos K h hsupp l ω J hacc
  rw [← rt.localX_eq_innerFunEquiv_snd (D := D) (hDI := hDI) J ω] at htest
  have hloc := rt.localTest_pos_isLocalEmbedding (D := D) (hDI := hDI)
    B h hsupp l J (rt.localX J.2 ω) htest
  rw [← rt.localW_of_phaseFiber hω J, ← rt.localB_of_phaseFiber hω J] at hloc
  exact hloc

lemma innerLaw_mass_pos_isClassHom (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {x : ↥rt.I → U} (hx : 0 < (rt.innerLaw B hpos hE).mass x) :
    IsClassHom (rt.innerGraph) (fun z : ↥rt.I => rt.colour z.1) B x := by
  classical
  by_contra hnot
  have hmass : (rt.innerLaw B hpos hE).mass x = 0 := by
    change treeHomMass (rt.innerGraph) (fun z : ↥rt.I => rt.colour z.1) B x /
        (ecard B.G : ℝ) = 0
    unfold treeHomMass
    rw [if_neg hnot]
    simp
  linarith

lemma otherBlockLaw_mass_pos_blockDist {D : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (b : rt.OtherBlockIndex D r1 r2)
    (h : 0 < (rt.otherBlockLaw B hpos D K x r1 r2).mass g) :
    0 < (rt.blockDist B hpos D K x b.1).mass (g b) := by
  classical
  exact FinProb.pi_mass_pos_factor
    (fun b : rt.OtherBlockIndex D r1 r2 => rt.blockDist B hpos D K x b.1) g b h

lemma newRoot_adj_of_otherBlockLaw_mass_pos {D : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r1 r2 : ↥(rt.Rset D))
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (r : ↥(rt.Rset D)) (hr1 : r ≠ r1) (hr2 : r ≠ r2)
    (h : 0 < (rt.otherBlockLaw B hpos D K x r1 r2).mass g) :
    B.G.Adj (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))
      ((g ⟨Sum.inr r, by simpa using hr1, by simpa using hr2⟩)
        (rt.rootSingleton D r)) := by
  classical
  let b : rt.OtherBlockIndex D r1 r2 :=
    ⟨Sum.inr r, by simpa using hr1, by simpa using hr2⟩
  have hbpos := rt.otherBlockLaw_mass_pos_blockDist B hpos K x r1 r2 g b h
  have hstep : 0 < (LeafCondition.hostStep B hpos
      (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).mass
      ((g b) (rt.rootSingleton D r)) := by
    rw [← rt.blockDist_inr_mass_eq B hpos D K x r (g b)]
    exact hbpos
  exact LeafCondition.hostStep_mass_pos_adj (B := B) hpos hstep

set_option maxHeartbeats 1000000 in
lemma hatPi_pos_adj_colour {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U)
    (hz : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b)
    (a : U)
    (hposa : 0 < rt.hatPi B hpos hE D K h hU uI yI hyB f b z a)
    (r : ↥(rt.Rset D))
    (hr : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ = yI) :
    B.G.Adj b a ∧ B.colour a = rt.colour r.1 := by
  classical
  have hτ : 0 < τ := hphase.1
  have hSupport : rt.phaseSupport B D h := hphase.2.2.2.1
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z)
  have hz' := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  obtain ⟨hEpos, hmean⟩ := hz'
  have hden : τ ≤ p.condExpect E (rt.localWeight h hU) := by
    change τ ≤ rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z)
    exact hmean
  have hdenpos : 0 < p.condExpect E (rt.localWeight h hU) :=
    lt_of_lt_of_le hτ hden
  let fnum : rt.Sample U → ℝ := fun ω =>
    rt.localWeight h hU ω * (if ω.1 uI = a then 1 else 0)
  have hfnum_nonneg : ∀ ω : rt.Sample U, 0 ≤ fnum ω := by
    intro ω
    have hnn : 0 ≤ rt.localWeight h hU ω :=
      (hSupport Uset hU (rt.localX hU ω) (rt.localW Uset ω) (rt.localB Uset ω)).1
    by_cases hxa : ω.1 uI = a <;> simp [fnum, hxa, hnn]
  have hhat_eq : rt.hatPi B hpos hE D K h hU uI yI hyB f b z a =
      p.condExpect E fnum / p.condExpect E (rt.localWeight h hU) := rfl
  have hnum_nonneg : 0 ≤ p.condExpect E fnum :=
    condExpect_nonneg p E hfnum_nonneg
  have hnum_pos : 0 < p.condExpect E fnum := by
    by_contra hle
    have hnum0 : p.condExpect E fnum = 0 :=
      le_antisymm (le_of_not_gt hle) hnum_nonneg
    have hcontra : (0 : ℝ) < 0 := by
      rw [hhat_eq, hnum0] at hposa
      simpa using hposa
    exact lt_irrefl _ hcontra
  obtain ⟨ω, hωE, hmass, hfnum_pos⟩ :=
    LeafCondition.exists_pos_of_condExpect_pos p E hfnum_nonneg hnum_pos
  have hxa : ω.1 uI = a := by
    by_contra hne
    have hfzero : fnum ω = 0 := by simp [fnum, hne]
    rw [hfzero] at hfnum_pos
    exact lt_irrefl _ hfnum_pos
  have hlocalpos : 0 < rt.localWeight h hU ω := by
    simpa [fnum, hxa] using hfnum_pos
  have hEω : rt.localW Uset ω = f ∧ rt.localB Uset ω =
      rt.boundaryRecord Uset yI b z := by
    have hmem := hωE
    change ω ∈ rt.localEvent hU f (rt.boundaryRecord Uset yI b z) at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hloc := (hSupport Uset hU (rt.localX hU ω) (rt.localW Uset ω)
    (rt.localB Uset ω)).2.2 hlocalpos
  have hB_y : rt.localB Uset ω ⟨yI.1, hyB⟩ = b := by
    rw [hEω.2]
    exact rt.boundaryRecord_apply_eq Uset yI b z ⟨yI.1, hyB⟩ rfl
  have hX_u : rt.localX hU ω ⟨uI.1, huU⟩ = a := by
    rw [rt.localX_u_eq hU uI huU ω]
    exact hxa
  let zu : ↥Uset ⊕ (↥(rt.Rset Uset) ⊕ ↥(rt.Bset Uset)) :=
    Sum.inl ⟨uI.1, huU⟩
  let zy : ↥Uset ⊕ (↥(rt.Rset Uset) ⊕ ↥(rt.Bset Uset)) :=
    Sum.inr (Sum.inr ⟨yI.1, hyB⟩)
  have hzu_fun : rt.localFun (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω) zu = a := by
    change rt.localX hU ω ⟨uI.1, huU⟩ = a
    exact hX_u
  have hzy_fun : rt.localFun (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω) zy = b := by
    change rt.localB Uset ω ⟨yI.1, hyB⟩ = b
    exact hB_y
  have hadj_ab : B.G.Adj a b := by
    have h := hloc.2.1 zu zy huy
    rw [hzu_fun, hzy_fun] at h
    exact h
  have hzu_vert : rt.localVertex (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω) zu = uI.1 := rfl
  have hcolour_u : B.colour a = rt.colour uI.1 := by
    have h := hloc.2.2 zu
    rw [hzu_fun, hzu_vert] at h
    exact h
  have hradj : rt.G.Adj r.1 yI.1 := by
    rw [← hr]
    exact rt.rootParent_adj (r := ⟨r.1, rt.Rset_subset_R D r.2⟩)
  have hriy : rt.colour r.1 ≠ rt.colour yI.1 := rt.colour_proper hradj
  have huiy : rt.colour uI.1 ≠ rt.colour yI.1 := rt.colour_proper huy
  have hcolour_ur : rt.colour uI.1 = rt.colour r.1 := by
    cases hu : rt.colour uI.1 <;> cases hy : rt.colour yI.1 <;>
      cases hrr : rt.colour r.1 <;> simp_all
  exact ⟨hadj_ab.symm, hcolour_u.trans hcolour_ur⟩

set_option maxHeartbeats 1000000 in
lemma resamplingLaw_mass_pos_coord_adj_colour {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (huy : rt.G.Adj uI.1 yI.1)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (hcolb : B.colour b = rt.colour yI.1)
    (r : ↥(rt.Rset D))
    (hr : rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩ = yI)
    (p : rt.ResampleData U Uset yI)
    (hp : 0 < (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB f b hF).mass p)
    (a : U) (ha : a = p.2.1 ∨ a = p.2.2) :
    B.G.Adj b a ∧ B.colour a = rt.colour r.1 := by
  classical
  rcases p with ⟨o, a1, a2⟩
  have hradj : rt.G.Adj r.1 yI.1 := by
    rw [← hr]
    exact rt.rootParent_adj (r := ⟨r.1, rt.Rset_subset_R D r.2⟩)
  have hriy : rt.colour r.1 ≠ rt.colour yI.1 := rt.colour_proper hradj
  cases o with
  | none =>
      change 0 < rt.failureKernel B hpos hE D K h hU uI yI huU hyB τ f b hF
        a1 a2 at hp
      change 0 < (1 - (rt.condZLaw B hpos hE D K hU yI f b hF).prob
          (rt.Gamma B hpos hE D K h hU yI hyB τ f b)) *
        ((LeafCondition.hostStep B hpos b).mass a1 *
          (LeafCondition.hostStep B hpos b).mass a2) at hp
      have htop : (rt.condZLaw B hpos hE D K hU yI f b hF).prob
          (rt.Gamma B hpos hE D K h hU yI hyB τ f b) ≤ 1 :=
        (rt.condZLaw B hpos hE D K hU yI f b hF).prob_le_one _
      have h1S : 0 ≤ 1 - (rt.condZLaw B hpos hE D K hU yI f b hF).prob
          (rt.Gamma B hpos hE D K h hU yI hyB τ f b) := by linarith
      have hprod : 0 ≤ (LeafCondition.hostStep B hpos b).mass a1 *
          (LeafCondition.hostStep B hpos b).mass a2 :=
        mul_nonneg (FinProb.mass_nonneg (LeafCondition.hostStep B hpos b) a1)
          (FinProb.mass_nonneg (LeafCondition.hostStep B hpos b) a2)
      have h1 := LeafCondition.pos_of_mul_pos hp h1S hprod
      have h2 := LeafCondition.pos_of_mul_pos h1.2
        (FinProb.mass_nonneg (LeafCondition.hostStep B hpos b) a1)
        (FinProb.mass_nonneg (LeafCondition.hostStep B hpos b) a2)
      have hadj1 := LeafCondition.hostStep_mass_pos_adj (B := B) hpos h2.1
      have hadj2 := LeafCondition.hostStep_mass_pos_adj (B := B) hpos h2.2
      have hne1 : B.colour a1 ≠ rt.colour yI.1 := by
        intro hc
        have hbb : B.colour b = B.colour a1 := hcolb.trans hc.symm
        exact (B.proper hadj1) hbb
      have hne2 : B.colour a2 ≠ rt.colour yI.1 := by
        intro hc
        have hbb : B.colour b = B.colour a2 := hcolb.trans hc.symm
        exact (B.proper hadj2) hbb
      rcases ha with rfl | rfl
      · exact ⟨hadj1, LeafCondition.colour_eq_of_ne_bool hne1 hriy⟩
      · exact ⟨hadj2, LeafCondition.colour_eq_of_ne_bool hne2 hriy⟩
  | some z' =>
      change 0 < rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2 at hp
      by_cases hz : z' ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b
      · change 0 < (if z' ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
            rt.condZ_WX B hpos hE D K hU yI f b z' *
              rt.hatPi B hpos hE D K h hU uI yI hyB f b z' a1 *
              rt.hatPi B hpos hE D K h hU uI yI hyB f b z' a2 else 0) at hp
        rw [if_pos hz] at hp
        have hc : 0 ≤ rt.condZ_WX B hpos hE D K hU yI f b z' :=
          rt.condZ_WX_nonneg B hpos hE D K hU yI f b z'
        have h1n : 0 ≤ rt.hatPi B hpos hE D K h hU uI yI hyB f b z' a1 :=
          rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            f b z' a1
        have h2n : 0 ≤ rt.hatPi B hpos hE D K h hU uI yI hyB f b z' a2 :=
          rt.hatPi_nonneg B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            f b z' a2
        have hprod1 := LeafCondition.pos_of_mul_pos hp (mul_nonneg hc h1n) h2n
        have hprod2 := LeafCondition.pos_of_mul_pos hprod1.1 hc h1n
        have hcol1 := rt.hatPi_pos_adj_colour (D := D) (hDI := hDI) (Uset := Uset)
          B hpos hE K h δ τ c0 hphase hU uI yI huU hyB huy f b z' hz a1
          hprod2.2 r hr
        have hcol2 := rt.hatPi_pos_adj_colour (D := D) (hDI := hDI) (Uset := Uset)
          B hpos hE K h δ τ c0 hphase hU uI yI huU hyB huy f b z' hz a2
          hprod1.2 r hr
        rcases ha with rfl | rfl
        · exact hcol1
        · exact hcol2
      · exfalso
        change 0 < (if z' ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b then
            rt.condZ_WX B hpos hE D K hU yI f b z' *
              rt.hatPi B hpos hE D K h hU uI yI hyB f b z' a1 *
              rt.hatPi B hpos hE D K h hU uI yI hyB f b z' a2 else 0) at hp
        rw [if_neg hz] at hp
        exact lt_irrefl _ hp

lemma localX_apply_eq {D : Finset V}
    (J : Finset V) (hJ : J ∈ rt.components D) (ω : rt.Sample U) (v : V) (hv : v ∈ J) :
    rt.localX hJ ω ⟨v, hv⟩ = ω.1 ⟨v, rt.component_subset_I hJ hv⟩ := rfl

lemma fullMap_eq_localW (J : Finset V) (ω : rt.Sample U)
    (r : ↥rt.R) (hrJ : r.1 ∈ rt.Rset J) :
    rt.fullMap ω r.1 = rt.localW J ω ⟨r.1, hrJ⟩ := by
  rw [rt.fullMap_root (r := r)]
  have hsub : (⟨r.1, rt.Rset_subset_R J hrJ⟩ : ↥rt.R) = r := Subtype.ext rfl
  change ω.2 r = ω.2 ⟨r.1, rt.Rset_subset_R J hrJ⟩
  rw [hsub]

lemma eq_rootParent_of_adj {r : ↥rt.R} {v : V} (h : rt.G.Adj r.1 v) :
    v = (rt.rootParent r).1 :=
  (rt.exists_unique_root_nbr r.2).choose_spec.2 v h

lemma colour_root_of_inner_adj {B : BipartiteHost U} {s : rt.Sample U}
    {v r : V}
    (hInnerCol : B.colour (rt.fullMap s v) = rt.colour v)
    (hAdjB : B.G.Adj (rt.fullMap s v) (rt.fullMap s r))
    (hAdjT : rt.G.Adj v r) :
    B.colour (rt.fullMap s r) = rt.colour r := by
  have hBne : B.colour (rt.fullMap s v) ≠ B.colour (rt.fullMap s r) := B.proper hAdjB
  have hBne' : B.colour (rt.fullMap s r) ≠ B.colour (rt.fullMap s v) :=
    fun h => hBne h.symm
  have hTne : rt.colour r ≠ rt.colour v := (rt.colour_proper hAdjT).symm
  have h1 : B.colour (rt.fullMap s r) ≠ rt.colour v := by
    rw [← hInnerCol]
    exact hBne'
  exact LeafCondition.colour_eq_of_ne_bool h1 hTne

lemma fullMap_assemble_root_eq {D : Finset V} {Uset : Finset V} {yI : ↥rt.I}
    (hU : Uset ∈ rt.components D) (r1 r2 : ↥(rt.Rset D))
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (r : ↥(rt.Rset D)) (hr1 : r ≠ r1) (hr2 : r ≠ r2) :
    rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r.1 =
      (g ⟨Sum.inr r, by simpa using hr1, by simpa using hr2⟩)
        (rt.rootSingleton D r) := by
  classical
  rw [rt.fullMap_root (r := ⟨r.1, rt.Rset_subset_R D r.2⟩)]
  have hblock := rt.assemble_blockEquiv hU r1 r2 x g rdata (Sum.inr r)
    (by simpa using hr1) (by simpa using hr2)
  have h := congrFun hblock (rt.rootSingleton D r)
  change (rt.assemble hU r1 r2 x g rdata).1.2
      (rt.rootSingleton D r).1 = (g ⟨Sum.inr r, by simpa using hr1, by simpa using hr2⟩)
        (rt.rootSingleton D r) at h
  have hroot : (rt.rootSingleton D r).1 = (⟨r.1, rt.Rset_subset_R D r.2⟩ : ↥rt.R) := rfl
  rw [hroot] at h
  exact h

set_option maxHeartbeats 2000000 in
lemma assemble_root_adj_colour {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hinner : 0 < (rt.innerLaw B hpos hE).mass x)
    (hother : 0 < (rt.otherBlockLaw B hpos D K x r1 r2).mass g)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩ rt.eventXy yI (rt.bOf hyB x)))
    (hkernel : 0 < (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).mass rdata)
    (hacc : 0 < rt.acceptanceProduct B hpos D hDI K h l
      (rt.assemble hU r1 r2 x g rdata).1)
    (hω : (rt.assemble hU r1 r2 x g rdata).1 ∈ rt.phaseFiber D hDI l)
    (r : ↥rt.R) (w : V) (hwI : w ∈ rt.I) (hrw : rt.G.Adj r.1 w) :
    B.G.Adj (rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 w)
        (rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r.1) ∧
      B.colour (rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r.1) = rt.colour r.1 := by
  classical
  let s := rt.assemble hU r1 r2 x g rdata
  let ω := s.1
  let f := rt.fullMap ω
  have hInnerHom := rt.innerLaw_mass_pos_isClassHom B hpos hE hinner
  have hInnerCol : ∀ z : ↥rt.I, B.colour (x z) = rt.colour z.1 := hInnerHom.1
  have hsupp : rt.phaseSupport B D h := hphase.2.2.2.1
  have hb_eq : rt.bOf hyB x = x yI := by
    change x ⟨yI.1, rt.Bset_subset_I Uset hyB⟩ = x yI
    congr 1
  have hcolb : B.colour (rt.bOf hyB x) = rt.colour yI.1 := by
    rw [hb_eq]
    exact hInnerCol yI
  have hparent_eq : w = (rt.rootParent r).1 := rt.eq_rootParent_of_adj hrw
  change B.G.Adj (f w) (f r.1) ∧ B.colour (f r.1) = rt.colour r.1
  have hw_map : f w = x ⟨w, hwI⟩ := by
    change rt.fullMap ω w = x ⟨w, hwI⟩
    rw [rt.fullMap_inner (u := ⟨w, hwI⟩)]
    rfl
  by_cases hwD : w ∈ D
  · -- the root is a new root at a vertex in `D`
    have hrRsetD : r.1 ∈ rt.Rset D := by
      rw [rt.mem_Rset]
      exact ⟨r.2, w, hwD, hrw.symm⟩
    let rD : ↥(rt.Rset D) := ⟨r.1, hrRsetD⟩
    have hrootD_eq : (⟨rD.1, rt.Rset_subset_R D rD.2⟩ : ↥rt.R) = r := by
      apply Subtype.ext
      rfl
    have hInnerCol_w : B.colour (f w) = rt.colour w := by
      rw [hw_map]
      exact hInnerCol ⟨w, hwI⟩
    by_cases hsel1 : rD = r1
    · -- selected root `r1`
      have hrD1 : r.1 = r1.1 := congrArg Subtype.val hsel1
      have hroot_eq : r = ⟨r1.1, rt.Rset_subset_R D r1.2⟩ := by
        apply Subtype.ext
        exact hrD1
      have hwy : w = yI.1 := by
        rw [hparent_eq, hroot_eq]
        exact congrArg Subtype.val hr1
      have hfw_b : f w = rt.bOf hyB x := by
        rw [hw_map]
        have hsub : (⟨w, hwI⟩ : ↥rt.I) = yI := Subtype.ext hwy
        rw [hsub, ← hb_eq]
      have hfr : f r.1 = rdata.2.1 := by
        rw [hrD1]
        change rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r1.1 = rdata.2.1
        exact rt.fullMap_assemble_selected_value_left hU r1 r2 x g rdata
      have hsupp_res := rt.resamplingLaw_mass_pos_coord_adj_colour
        (D := D) (hDI := hDI) (Uset := Uset)
        B hpos hE K h δ τ c0 hphase hU uI yI huU hyB huy
        (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF hcolb r1 hr1 rdata hkernel
        rdata.2.1 (Or.inl rfl)
      refine ⟨?_, ?_⟩
      · rw [hfw_b, hfr]
        exact hsupp_res.1
      · rw [hfr, hrD1]
        exact hsupp_res.2
    · by_cases hsel2 : rD = r2
      · -- selected root `r2`
        have hrD2 : r.1 = r2.1 := congrArg Subtype.val hsel2
        have hroot_eq : r = ⟨r2.1, rt.Rset_subset_R D r2.2⟩ := by
          apply Subtype.ext
          exact hrD2
        have hwy : w = yI.1 := by
          rw [hparent_eq, hroot_eq]
          exact congrArg Subtype.val hr2
        have hfw_b : f w = rt.bOf hyB x := by
          rw [hw_map]
          have hsub : (⟨w, hwI⟩ : ↥rt.I) = yI := Subtype.ext hwy
          rw [hsub, ← hb_eq]
        have hfr : f r.1 = rdata.2.2 := by
          rw [hrD2]
          change rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 r2.1 = rdata.2.2
          exact rt.fullMap_assemble_selected_value_right hU r1 r2 h12 x g rdata
        have hsupp_res := rt.resamplingLaw_mass_pos_coord_adj_colour
          (D := D) (hDI := hDI) (Uset := Uset)
          B hpos hE K h δ τ c0 hphase hU uI yI huU hyB huy
          (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF hcolb r2 hr2 rdata hkernel
          rdata.2.2 (Or.inr rfl)
        refine ⟨?_, ?_⟩
        · rw [hfw_b, hfr]
          exact hsupp_res.1
        · rw [hfr, hrD2]
          exact hsupp_res.2
      · -- an ordinary new root
        have hadj_new := rt.newRoot_adj_of_otherBlockLaw_mass_pos B hpos K x r1 r2
          g rD hsel1 hsel2 hother
        have hw_eq_parent : w = (rt.rootParent ⟨rD.1, rt.Rset_subset_R D rD.2⟩).1 := by
          rw [hparent_eq]
        have hfw_new : f w = x (rt.rootParent ⟨rD.1, rt.Rset_subset_R D rD.2⟩) := by
          rw [hw_map]
          exact congrArg x (Subtype.ext hw_eq_parent)
        have hfr : f r.1 = (g ⟨Sum.inr rD, by simpa using hsel1, by simpa using hsel2⟩)
            (rt.rootSingleton D rD) := by
          change rt.fullMap (rt.assemble hU r1 r2 x g rdata).1 rD.1 =
            (g ⟨Sum.inr rD, by simpa using hsel1, by simpa using hsel2⟩)
              (rt.rootSingleton D rD)
          exact rt.fullMap_assemble_root_eq hU r1 r2 x g rdata rD hsel1 hsel2
        have hadj_f : B.G.Adj (f w) (f r.1) := by
          rw [hfw_new, hfr]
          exact hadj_new
        exact ⟨hadj_f, rt.colour_root_of_inner_adj hInnerCol_w hadj_f hrw.symm⟩
  · -- an `L` root, adjacent to a component of `I \ D`
    have hwID : w ∈ rt.I \ D := Finset.mem_sdiff.mpr ⟨hwI, hwD⟩
    obtain ⟨J, hJ, hwJ⟩ := rt.exists_component_mem hwID
    have hrRsetJ : r.1 ∈ rt.Rset J := by
      rw [rt.mem_Rset]
      exact ⟨r.2, w, hwJ, hrw.symm⟩
    let Jc : ↥(rt.components D) := ⟨J, hJ⟩
    have hloc := rt.acceptanceProduct_pos_localEmbedding (D := D) (hDI := hDI)
      B hpos K h hsupp l ω hω Jc hacc
    let zw : ↥J ⊕ (↥(rt.Rset J) ⊕ ↥(rt.Bset J)) := Sum.inl ⟨w, hwJ⟩
    let zr : ↥J ⊕ (↥(rt.Rset J) ⊕ ↥(rt.Bset J)) :=
      Sum.inr (Sum.inl ⟨r.1, hrRsetJ⟩)
    have hzw_vert : rt.localVertex (rt.localX Jc.2 ω) (rt.localW J ω)
        (rt.localB J ω) zw = w := rfl
    have hzr_vert : rt.localVertex (rt.localX Jc.2 ω) (rt.localW J ω)
        (rt.localB J ω) zr = r.1 := rfl
    have hlocal_adj := hloc.2.1 zw zr (by
      rw [hzw_vert, hzr_vert]
      exact hrw.symm)
    have hlocal_w : rt.localFun (rt.localX Jc.2 ω) (rt.localW J ω)
        (rt.localB J ω) zw = f w := by
      change rt.localX hJ ω ⟨w, hwJ⟩ = f w
      rw [rt.localX_apply_eq J hJ ω w hwJ]
      change x ⟨w, rt.component_subset_I hJ hwJ⟩ = f w
      have hx_eq : x ⟨w, rt.component_subset_I hJ hwJ⟩ = x ⟨w, hwI⟩ :=
        congrArg x (Subtype.ext rfl)
      rw [hx_eq, ← hw_map]
    have hlocal_r : rt.localFun (rt.localX Jc.2 ω) (rt.localW J ω)
        (rt.localB J ω) zr = f r.1 := by
      change rt.localW J ω ⟨r.1, hrRsetJ⟩ = rt.fullMap ω r.1
      exact (rt.fullMap_eq_localW J ω r hrRsetJ).symm
    have hadj_f : B.G.Adj (f w) (f r.1) := by
      rw [← hlocal_w, ← hlocal_r]
      exact hlocal_adj
    have hloc_col := hloc.2.2 zr
    rw [hlocal_r] at hloc_col
    have hcolour : B.colour (f r.1) = rt.colour r.1 := by
      change B.colour (f r.1) = rt.colour r.1 at hloc_col
      exact hloc_col
    exact ⟨hadj_f, hcolour⟩

set_option maxHeartbeats 2000000 in
theorem isClassHom_assemble {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (x : ↥rt.I → U)
    (g : (b : rt.OtherBlockIndex D r1 r2) →
      ↥(rt.rootBlockIndex D b.1) → U)
    (rdata : rt.ResampleData U Uset yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (hinner : 0 < (rt.innerLaw B hpos hE).mass x)
    (hother : 0 < (rt.otherBlockLaw B hpos D K x r1 r2).mass g)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩ rt.eventXy yI (rt.bOf hyB x)))
    (hkernel : 0 < (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).mass rdata)
    (hacc : 0 < rt.acceptanceProduct B hpos D hDI K h l
      (rt.assemble hU r1 r2 x g rdata).1)
    (hω : (rt.assemble hU r1 r2 x g rdata).1 ∈ rt.phaseFiber D hDI l) :
    IsClassHom rt.G rt.colour B
      (rt.fullMap (rt.assemble hU r1 r2 x g rdata).1) := by
  classical
  let s := rt.assemble hU r1 r2 x g rdata
  let ω := s.1
  let f := rt.fullMap ω
  change IsClassHom rt.G rt.colour B f
  have hInnerHom := rt.innerLaw_mass_pos_isClassHom B hpos hE hinner
  have root_support : ∀ (r : ↥rt.R) (w : V) (hwI : w ∈ rt.I),
      rt.G.Adj r.1 w →
      B.G.Adj (f w) (f r.1) ∧ B.colour (f r.1) = rt.colour r.1 := by
    intro r w hwI hrw
    exact rt.assemble_root_adj_colour (D := D) (hDI := hDI) (Uset := Uset)
      B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 huy hr1 hr2
      x g rdata l hinner hother hF hkernel hacc hω r w hwI hrw
  constructor
  · intro v
    by_cases hvR : v ∈ rt.R
    · let vr : ↥rt.R := ⟨v, hvR⟩
      have hroot := root_support vr (rt.rootParent vr).1 (rt.rootParent vr).2
        (rt.rootParent_adj vr)
      simpa using hroot.2
    · have hvI : v ∈ rt.I := (rt.mem_I).mpr hvR
      have hmap : f v = x ⟨v, hvI⟩ := by
        change rt.fullMap ω v = x ⟨v, hvI⟩
        rw [rt.fullMap_inner (u := ⟨v, hvI⟩)]
        rfl
      rw [hmap]
      exact hInnerHom.1 ⟨v, hvI⟩
  · intro u v huv
    by_cases huR : u ∈ rt.R
    · by_cases hvR : v ∈ rt.R
      · exact (rt.R_independent huR hvR huv).elim
      · have hvI : v ∈ rt.I := (rt.mem_I).mpr hvR
        have hroot := root_support ⟨u, huR⟩ v hvI huv
        exact hroot.1.symm
    · by_cases hvR : v ∈ rt.R
      · have huI : u ∈ rt.I := (rt.mem_I).mpr huR
        have hroot := root_support ⟨v, hvR⟩ u huI huv.symm
        exact hroot.1
      · have huI : u ∈ rt.I := (rt.mem_I).mpr huR
        have hvI : v ∈ rt.I := (rt.mem_I).mpr hvR
        have humap : f u = x ⟨u, huI⟩ := by
          change rt.fullMap ω u = x ⟨u, huI⟩
          rw [rt.fullMap_inner (u := ⟨u, huI⟩)]
          rfl
        have hvmap : f v = x ⟨v, hvI⟩ := by
          change rt.fullMap ω v = x ⟨v, hvI⟩
          rw [rt.fullMap_inner (u := ⟨v, hvI⟩)]
          rfl
        rw [humap, hvmap]
        exact hInnerHom.2 (by simpa using huv)

lemma extendedLaw_mass_pos {D : Finset V} {hDI : D ⊆ rt.I} {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {s : rt.ExtSample U Uset yI}
    (hmass : 0 < (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn).mass s) :
    ∃ (x : ↥rt.I → U)
      (g : (b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U)
      (rdata : rt.ResampleData U Uset yI),
      0 < (rt.innerLaw B hpos hE).mass x ∧
      0 < (rt.otherBlockLaw B hpos D K x r1 r2).mass g ∧
      0 < (rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn x g).mass rdata ∧
      rt.assemble hU r1 r2 x g rdata = s := by
  classical
  let p := rt.innerLaw B hpos hE
  let q := fun x : ↥rt.I → U => rt.otherBlockLaw B hpos D K x r1 r2
  let k := fun (x : ↥rt.I → U)
      (g : (b : rt.OtherBlockIndex D r1 r2) →
        ↥(rt.rootBlockIndex D b.1) → U) =>
    rt.extendedKernel B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn x g
  let K1 := fun x : ↥rt.I → U =>
    (q x).bind (fun g => (k x g).map (rt.assemble hU r1 r2 x g))
  have hlaw : rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn = p.bind K1 := rfl
  rw [hlaw] at hmass
  obtain ⟨x, hx, hK1⟩ := LeafCondition.FinProb.bind_mass_pos p K1 s hmass
  have hK1' : 0 < ((q x).bind
      (fun g => (k x g).map (rt.assemble hU r1 r2 x g))).mass s := hK1
  obtain ⟨g, hg, hmap⟩ := LeafCondition.FinProb.bind_mass_pos (q x)
    (fun g => (k x g).map (rt.assemble hU r1 r2 x g)) s hK1'
  obtain ⟨rdata, hassemble, hkernel⟩ :=
    LeafCondition.FinProb.map_mass_pos (k x g) (rt.assemble hU r1 r2 x g) s hmap
  exact ⟨x, g, rdata, hx, hg, hkernel, hassemble⟩

lemma defaultResamplingLaw_mass_eq_zero_of_option_some
    (B : BipartiteHost U) (hn : 0 < B.n) (Uset : Finset V) (yI : ↥rt.I)
    (rdata : rt.ResampleData U Uset yI)
    {z' : ↥(rt.Bset Uset \ {yI.1}) → U} (hz : rdata.1 = some z') :
    (rt.defaultResamplingLaw B hn Uset yI).mass rdata = 0 := by
  classical
  let a0 : U :=
    Classical.choice (Fintype.card_pos_iff.mp
      (by simpa [BipartiteHost.n] using hn))
  change (if rdata = (none, a0, a0) then (1 : ℝ) else 0) = 0
  have hne : rdata ≠ (none, a0, a0) := by
    intro h
    have h1 : rdata.1 = none := by
      rw [h]
    rw [hz] at h1
    exact Option.some_ne_none z' h1
  simp [hne]

set_option maxHeartbeats 2000000 in
theorem extendedLaw_classHom_of_comparison {D : Finset V} {hDI : D ⊆ rt.I}
    {Uset : Finset V}
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (l : ↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)
    (s : rt.ExtSample U Uset yI) {ε : ℝ}
    (hmass : 0 < (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn).mass s)
    (hcomp : s ∈ rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε)
    (hacc : 0 < rt.acceptanceProduct B hpos D hDI K h l s.1)
    (hω : s.1 ∈ rt.phaseFiber D hDI l) :
    IsClassHom rt.G rt.colour B (rt.fullMap s.1) := by
  classical
  obtain ⟨x, g, rdata, hinner, hother, hkernel, hs⟩ :=
    rt.extendedLaw_mass_pos B hpos hE K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn hmass
  have hcomp' : rt.assemble hU r1 r2 x g rdata ∈
      rt.comparisonEvent B hpos hE D K hU uI yI huU hyB ε := by
    rwa [← hs] at hcomp
  obtain ⟨z', hz⟩ := rt.assemble_comparisonEvent_option_some (D := D)
    (Uset := Uset) (yI := yI) (hU := hU) B hpos hE K uI yI huU hyB r1 r2
    x g rdata hcomp'
  have hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU (rt.fOf hU r1 r2 g) ∩ rt.eventXy yI (rt.bOf hyB x)) := by
    by_contra hnot
    have hK := rt.extendedKernel_eq_default_of_not_pos (D := D) (Uset := Uset)
      (yI := yI) B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
      x g hnot
    rw [hK] at hkernel
    have hzero := rt.defaultResamplingLaw_mass_eq_zero_of_option_some B hn Uset yI
      rdata hz
    linarith
  have hKres : 0 < (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB (rt.fOf hU r1 r2 g) (rt.bOf hyB x) hF).mass rdata := by
    have hK := rt.extendedKernel_eq_resamplingLaw_of_pos (D := D) (Uset := Uset)
      (yI := yI) B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
      x g hF
    rwa [hK] at hkernel
  have hacc' : 0 < rt.acceptanceProduct B hpos D hDI K h l
      (rt.assemble hU r1 r2 x g rdata).1 := by
    rwa [← hs] at hacc
  have hω' : (rt.assemble hU r1 r2 x g rdata).1 ∈ rt.phaseFiber D hDI l := by
    rwa [← hs] at hω
  have hclass := rt.isClassHom_assemble (D := D) (hDI := hDI) (Uset := Uset)
    B hpos hE K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 huy hr1 hr2
    x g rdata l hinner hother hF hKres hacc' hω'
  rwa [hs] at hclass

end LeafRootedTree

end LeafCondition
