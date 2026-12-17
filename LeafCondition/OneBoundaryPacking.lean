import LeafCondition.OneBoundaryMass
import LeafCondition.Packing

/-!
# Packing for the one-boundary argument

This file defines the conditional accepted weight on the interior `U`-embeddings
given `(W_U, X_y)`, proves its total mass and atom bounds, and its support
(injectivity).  These are the hypotheses of the abstract packing lemma.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The conditional accepted weight on the interior assignment `xU`, given the
local data `(W_U, X_y)`. -/
noncomputable def oneBoundaryInteriorWeight
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (xU : ↥Uset → U) : ℝ := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  exact (∑ ω ∈ E, if rt.localX hU ω = xU then
      p.mass ω * rt.localWeight h hU ω else 0) / p.prob E

set_option maxHeartbeats 1000000 in
/-- The total conditional accepted weight is the conditional mean of `h_U`. -/
lemma oneBoundaryInteriorWeight_total
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U) :
    ∑ xU : ↥Uset → U,
        rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU =
      rt.phaseMean B hpos hE D K h hU f (rt.boundaryRecord Uset yI b z0) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  have hdef : ∀ xU : ↥Uset → U,
      rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU =
        (∑ ω ∈ E, if rt.localX hU ω = xU then
          p.mass ω * rt.localWeight h hU ω else 0) / p.prob E := by
    intro xU
    unfold oneBoundaryInteriorWeight
    rfl
  rw [Finset.sum_congr rfl (fun xU _ => hdef xU)]
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ ω : rt.Sample U,
      ∑ xU : ↥Uset → U,
          (if rt.localX hU ω = xU then
            p.mass ω * rt.localWeight h hU ω else 0) =
        p.mass ω * rt.localWeight h hU ω := by
    intro ω
    have h := Finset.sum_ite_eq (Finset.univ : Finset (↥Uset → U))
      (rt.localX hU ω) (fun _ => p.mass ω * rt.localWeight h hU ω)
    simpa using h
  rw [Finset.sum_congr rfl (fun ω _ => hinner ω)]
  unfold phaseMean FinProb.condExpect
  rfl

set_option maxHeartbeats 1000000 in
/-- The single-coordinate atom of the interior weight is at most `δ`. -/
lemma oneBoundaryInteriorWeight_atom_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hEpos : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)))
    (v : ↥Uset) (a : U) :
    ∑ xU : ↥Uset → U,
        (if xU v = a then
          rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU else 0) ≤ δ := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  let c : rt.Sample U → ℝ := fun ω => p.mass ω * rt.localWeight h hU ω
  have hdef : ∀ xU : ↥Uset → U,
      rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU =
        (∑ ω ∈ E, if rt.localX hU ω = xU then c ω else 0) / p.prob E := by
    intro xU
    unfold oneBoundaryInteriorWeight
    rfl
  have hterm : ∀ xU : ↥Uset → U,
      (if xU v = a then
        rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU else 0) =
      (∑ ω ∈ E,
          if xU v = a then
            (if rt.localX hU ω = xU then c ω else 0) else 0) / p.prob E := by
    intro xU
    rw [hdef xU]
    by_cases hv : xU v = a
    · simp [hv]
    · simp [hv]
  rw [Finset.sum_congr rfl (fun xU _ => hterm xU)]
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ ω : rt.Sample U,
      ∑ xU : ↥Uset → U,
          (if xU v = a then
            (if rt.localX hU ω = xU then c ω else 0) else 0) =
        if rt.localX hU ω v = a then c ω else 0 := by
    intro ω
    have hrewrite : ∀ xU : ↥Uset → U,
        (if xU v = a then
          (if rt.localX hU ω = xU then c ω else 0) else 0) =
        (if rt.localX hU ω = xU then
          (if xU v = a then c ω else 0) else 0) := by
      intro xU
      by_cases h1 : xU v = a <;> by_cases h2 : rt.localX hU ω = xU <;>
        simp [h1, h2]
    calc
      ∑ xU, (if xU v = a then
          (if rt.localX hU ω = xU then c ω else 0) else 0)
          = ∑ xU, (if rt.localX hU ω = xU then
              (if xU v = a then c ω else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro xU _
            exact hrewrite xU
      _ = if rt.localX hU ω v = a then c ω else 0 := by
            have h := Finset.sum_ite_eq (Finset.univ : Finset (↥Uset → U))
              (rt.localX hU ω) (fun xU => if xU v = a then c ω else 0)
            simpa using h
  rw [Finset.sum_congr rfl (fun ω _ => hinner ω)]
  have hsum_eq :
      (∑ ω ∈ E, if rt.localX hU ω v = a then c ω else 0) =
        ∑ ω ∈ E, p.mass ω * (rt.localWeight h hU ω *
          (if rt.localX hU ω v = a then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hv : rt.localX hU ω v = a
    · simp [hv, c, mul_assoc]
    · simp [hv]
  rw [hsum_eq]
  change p.condExpect E (fun ω => rt.localWeight h hU ω *
    (if rt.localX hU ω v = a then 1 else 0)) ≤ δ
  have hatom := hphase.2.2.2.2.1 Uset hU f (rt.boundaryRecord Uset yI b z0) hEpos v a
  simpa only [E, localWeight] using hatom

set_option maxHeartbeats 1000000 in
/-- Positive interior weight forces the interior assignment to be injective. -/
lemma oneBoundaryInteriorWeight_pos_injective
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hEpos : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)))
    (xU : ↥Uset → U)
    (hx : rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU ≠ 0) :
    Function.Injective xU := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  let S := E.filter (fun ω => rt.localX hU ω = xU)
  have hnum : (∑ ω ∈ E, if rt.localX hU ω = xU then
      p.mass ω * rt.localWeight h hU ω else 0) ≠ 0 := by
    intro h0
    apply hx
    have hdef : rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU =
        (∑ ω ∈ E, if rt.localX hU ω = xU then
          p.mass ω * rt.localWeight h hU ω else 0) / p.prob E := by
      unfold oneBoundaryInteriorWeight
      rfl
    rw [hdef, h0, zero_div]
  have hnumS : (∑ ω ∈ S, p.mass ω * rt.localWeight h hU ω) ≠ 0 := by
    intro h0
    apply hnum
    rw [← Finset.sum_filter]
    exact h0
  have hnotall : ¬ ∀ ω ∈ S, p.mass ω * rt.localWeight h hU ω = 0 := by
    intro hall
    exact hnumS (Finset.sum_eq_zero hall)
  push_neg at hnotall
  obtain ⟨ω, hωS, hne⟩ := hnotall
  have hnn_mass : 0 ≤ p.mass ω := p.nonneg ω
  have hnn_weight : 0 ≤ rt.localWeight h hU ω :=
    (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω)).1
  have hpos : 0 < p.mass ω * rt.localWeight h hU ω :=
    lt_of_le_of_ne (mul_nonneg hnn_mass hnn_weight) (Ne.symm hne)
  obtain ⟨_, hlocalpos⟩ := LeafCondition.pos_of_mul_pos hpos hnn_mass hnn_weight
  have hloc := (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
    (rt.localB Uset ω)).2.2 hlocalpos
  have hxeq : rt.localX hU ω = xU := (Finset.mem_filter.mp hωS).2
  rw [← hxeq]
  exact LeafRootedTree.IsLocalEmbedding.injective hloc

set_option maxHeartbeats 1000000 in
/-- Positive interior weight forces the interior assignment to be a local
embedding of `U ∪ R_U ∪ B_U` with the prescribed boundary record. -/
lemma oneBoundaryInteriorWeight_pos_isLocalEmbedding
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hEpos : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)))
    (xU : ↥Uset → U)
    (hx : rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU ≠ 0) :
    rt.IsLocalEmbedding B xU f (rt.boundaryRecord Uset yI b z0) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  let S := E.filter (fun ω => rt.localX hU ω = xU)
  have hnum : (∑ ω ∈ E, if rt.localX hU ω = xU then
      p.mass ω * rt.localWeight h hU ω else 0) ≠ 0 := by
    intro h0
    apply hx
    have hdef : rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU =
        (∑ ω ∈ E, if rt.localX hU ω = xU then
          p.mass ω * rt.localWeight h hU ω else 0) / p.prob E := by
      unfold oneBoundaryInteriorWeight
      rfl
    rw [hdef, h0, zero_div]
  have hnumS : (∑ ω ∈ S, p.mass ω * rt.localWeight h hU ω) ≠ 0 := by
    intro h0
    apply hnum
    rw [← Finset.sum_filter]
    exact h0
  have hnotall : ¬ ∀ ω ∈ S, p.mass ω * rt.localWeight h hU ω = 0 := by
    intro hall
    exact hnumS (Finset.sum_eq_zero hall)
  push_neg at hnotall
  obtain ⟨ω, hωS, hne⟩ := hnotall
  have hnn_mass : 0 ≤ p.mass ω := p.nonneg ω
  have hnn_weight : 0 ≤ rt.localWeight h hU ω :=
    (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
      (rt.localB Uset ω)).1
  have hpos : 0 < p.mass ω * rt.localWeight h hU ω :=
    lt_of_le_of_ne (mul_nonneg hnn_mass hnn_weight) (Ne.symm hne)
  obtain ⟨_, hlocalpos⟩ := LeafCondition.pos_of_mul_pos hpos hnn_mass hnn_weight
  have hloc := (hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
    (rt.localB Uset ω)).2.2 hlocalpos
  have hωE : ω ∈ rt.localEvent hU f (rt.boundaryRecord Uset yI b z0) := by
    have h := (Finset.mem_filter.mp hωS).1
    simpa [E] using h
  have hmem := Finset.mem_filter.mp hωE
  have hW : rt.localW Uset ω = f := hmem.2.1
  have hB : rt.localB Uset ω = rt.boundaryRecord Uset yI b z0 := hmem.2.2
  have hloc' : rt.IsLocalEmbedding B (rt.localX hU ω) f
      (rt.boundaryRecord Uset yI b z0) := by
    simpa [hW, hB] using hloc
  have hxeq : rt.localX hU ω = xU := (Finset.mem_filter.mp hωS).2
  rw [← hxeq]
  exact hloc'

set_option maxHeartbeats 1000000 in
/-- The packing lemma applied at a good tuple `(f, b)`: there is a large family
of pairwise disjoint injective interior `U`-embeddings avoiding `F`. -/
lemma oneBoundaryInteriorWeight_exists_packing
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → U)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hEpos : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)))
    (hmean : τ ≤ rt.phaseMean B hpos hE D K h hU f
      (rt.boundaryRecord Uset yI b z0))
    (F : Finset U) :
    ∃ S : Finset (↥Uset → U),
      (∀ xU ∈ S, 0 < rt.oneBoundaryInteriorWeight B hpos hE D K h hU
        yI hyB z0 f b xU) ∧
      (∀ xU ∈ S, Function.Injective xU) ∧
      (∀ xU ∈ S, Disjoint (Finset.univ.image xU) F) ∧
      (∀ xU ∈ S, ∀ xU' ∈ S, xU ≠ xU' →
        Disjoint (Finset.univ.image xU) (Finset.univ.image xU')) ∧
      τ ≤ (Fintype.card ↥Uset : ℝ) ^ 2 * δ * (S.card : ℝ) +
        (Fintype.card ↥Uset : ℝ) * δ * (F.card : ℝ) := by
  classical
  haveI : Nonempty ↥Uset := by
    obtain ⟨x, hx⟩ := rt.component_nonempty hU
    exact ⟨⟨x, hx⟩⟩
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.localEvent hU f (rt.boundaryRecord Uset yI b z0)
  let w : (↥Uset → U) → ℝ := fun xU =>
    rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU
  have hw : ∀ xU : ↥Uset → U, 0 ≤ w xU := by
    intro xU
    have hdef : w xU = (∑ ω ∈ E, if rt.localX hU ω = xU then
        p.mass ω * rt.localWeight h hU ω else 0) / p.prob E := by
      unfold w oneBoundaryInteriorWeight
      rfl
    rw [hdef]
    refine div_nonneg (Finset.sum_nonneg ?_) (le_of_lt hEpos)
    intro ω _
    split_ifs with hω
    · exact mul_nonneg (p.nonneg ω)
        ((hphase.2.2.2.1 Uset hU (rt.localX hU ω) (rt.localW Uset ω)
          (rt.localB Uset ω)).1)
    · exact le_rfl
  have htotal : τ ≤ ∑ xU : ↥Uset → U, w xU := by
    have htot := rt.oneBoundaryInteriorWeight_total B hpos hE D K h hU yI hyB
      z0 f b
    change τ ≤ ∑ xU : ↥Uset → U,
      rt.oneBoundaryInteriorWeight B hpos hE D K h hU yI hyB z0 f b xU
    rw [htot]
    exact hmean
  have hatom : ∀ (v : ↥Uset) (a : U),
      (∑ xU : ↥Uset → U, if xU v = a then w xU else 0) ≤ δ := by
    intro v a
    exact rt.oneBoundaryInteriorWeight_atom_le B hpos hE D hDI K h δ τ c0
      hphase hU yI hyB z0 f b hEpos v a
  have hsupp : ∀ xU : ↥Uset → U, w xU ≠ 0 → Function.Injective xU := by
    intro xU hx
    exact rt.oneBoundaryInteriorWeight_pos_injective B hpos hE D hDI K h δ τ c0
      hphase hU yI hyB z0 f b hEpos xU hx
  exact LeafCondition.exists_packing (J := ↥Uset) (V := U) (w := w) (F := F)
    (τ := τ) (δ := δ) hw hphase.1 htotal hatom hsupp

end LeafRootedTree

end LeafCondition
