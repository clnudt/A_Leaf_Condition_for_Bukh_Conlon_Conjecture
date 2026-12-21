import LeafCondition.PhaseAcceptedLaw
import LeafCondition.ProbExtra

/-! # The acceptance-coin extension

The paper's acceptance event includes independent coins with success
probabilities given by the local phase weights.  We extend the extended sample
space by these coins; the probability that all coins succeed is the total
accepted mass.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- The Bernoulli law with success probability `p`. -/
noncomputable def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinProb Bool where
  mass b := if b then p else 1 - p
  nonneg b := by
    cases b with
    | false => simpa using sub_nonneg.mpr hp1
    | true => simpa using hp0
  sum_eq_one := by
    show (∑ b : Bool, (if b then p else 1 - p)) = 1
    rw [Fintype.sum_bool]
    simp

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The acceptance weight of an old component at a sample. -/
noncomputable def componentCoinProb
    (h : rt.PhaseWeights U) (D : Finset V) (hDI : D ⊆ rt.I)
    {Uset : Finset V} {yI : ↥rt.I}
    (s : rt.ExtSample U Uset yI) (J : ↥(rt.components D)) : ℝ :=
  rt.localTest h D hDI (rt.phaseCoords D hDI s.1) J
    ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)

/-- The coin-augmented extended law: sample the extended sample, then sample the
independent acceptance coins. -/
noncomputable def coinLaw
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    FinProb (rt.ExtSample U Uset yI × (↥(rt.components D) → Bool)) :=
  FinProb.bind (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn)
    (fun s => (FinProb.pi (fun J : ↥(rt.components D) =>
      bernoulli (rt.componentCoinProb h D hDI s J)
        (rt.localTest_nonneg B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
          ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J))
        (rt.localTest_le_one B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
          ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)))).map
      (fun c => (s, c)))

lemma coinLaw_mass_pair
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (s : rt.ExtSample U Uset yI) (c : ↥(rt.components D) → Bool) :
    (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).mass
        (s, c) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2
        hn).mass s *
      (FinProb.pi (fun J : ↥(rt.components D) =>
        bernoulli (rt.componentCoinProb h D hDI s J)
          (rt.localTest_nonneg B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
            ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J))
          (rt.localTest_le_one B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
            ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)))).mass c := by
  classical
  unfold coinLaw
  rw [FinProb.bind_apply]
  rw [Finset.sum_eq_single s]
  · simp only [FinProb.map_apply]
    simp
  · intro s' _ hs'
    have hzero : ((FinProb.pi (fun J : ↥(rt.components D) =>
        bernoulli (rt.componentCoinProb h D hDI s' J)
          (rt.localTest_nonneg B h hphase.2.2.2.1 (rt.phaseCoords D hDI s'.1) J
            ((rt.innerFunEquiv (U := U) D hDI s'.1.1).2 J))
          (rt.localTest_le_one B h hphase.2.2.2.1 (rt.phaseCoords D hDI s'.1) J
            ((rt.innerFunEquiv (U := U) D hDI s'.1.1).2 J)))).map
        (fun c => (s', c))).mass (s, c) = 0 := by
      rw [FinProb.map_apply]
      apply Finset.sum_eq_zero
      intro c' _
      simp [hs']
    rw [hzero, mul_zero]
  · intro hs
    simp at hs

set_option maxHeartbeats 1000000 in
/-- The probability that all acceptance coins succeed equals the total accepted
mass. -/
lemma coinLaw_allCoins_prob
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n) :
    (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun sc : rt.ExtSample U Uset yI × (↥(rt.components D) → Bool) =>
          sc.2 = (fun _ : ↥(rt.components D) => true))) =
      rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn := by
  classical
  have hprob : (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2
        hn).prob
        (Finset.univ.filter (fun sc : rt.ExtSample U Uset yI × (↥(rt.components D) → Bool) =>
          sc.2 = (fun _ : ↥(rt.components D) => true))) =
      ∑ s : rt.ExtSample U Uset yI,
        (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).mass
          (s, fun _ : ↥(rt.components D) => true) := by
    rw [FinProb.prob, Finset.sum_filter]
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_ite_eq']
    simp
  rw [hprob]
  have hterm : ∀ s : rt.ExtSample U Uset yI,
      (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).mass
          (s, fun _ : ↥(rt.components D) => true) =
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2
          hn).mass s *
        rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1 := by
    intro s
    rw [rt.coinLaw_mass_pair B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
      r1 r2 hn s (fun _ : ↥(rt.components D) => true)]
    have hpi : (FinProb.pi (fun J : ↥(rt.components D) =>
        bernoulli (rt.componentCoinProb h D hDI s J)
          (rt.localTest_nonneg B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
            ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J))
          (rt.localTest_le_one B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
            ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)))).mass
          (fun _ : ↥(rt.components D) => true) =
        ∏ J : ↥(rt.components D), rt.componentCoinProb h D hDI s J := by
      rw [FinProb.pi_apply]
      apply Finset.prod_congr rfl
      intro J _
      simp [bernoulli]
    rw [hpi]
    have hprod : (∏ J : ↥(rt.components D), rt.componentCoinProb h D hDI s J) =
        rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1 := by
      change (∏ J : ↥(rt.components D),
          rt.localTest h D hDI (rt.phaseCoords D hDI s.1) J
            ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)) =
        rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1
      rfl
    rw [hprod]
  simp_rw [hterm]
  rw [show rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn =
      ∑ s : rt.ExtSample U Uset yI,
        rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn s from rfl]
  rfl

end LeafRootedTree

end LeafCondition
