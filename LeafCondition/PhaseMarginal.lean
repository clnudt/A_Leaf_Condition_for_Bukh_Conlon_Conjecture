import LeafCondition.PhaseLaw
import LeafCondition.PhaseDefs
import LeafCondition.TreeBranch
import Mathlib

/-!
# Marginals of the phase law

We compute the marginal of a block coordinate in the product root law and the
joint law of `X_I` with one root block.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace FinProb

lemma pi_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p : ∀ i, FinProb (X i)) (i : ι) (y : X i) :
    (FinProb.pi p).prob
      (Finset.univ.filter (fun g : ∀ j, X j => g i = y)) = (p i).mass y := by
  classical
  let H := (j : {j : ι // j ≠ i}) → X j.1
  let S : Finset (∀ j, X j) :=
    Finset.univ.filter (fun g : ∀ j, X j => g i = y)
  change (FinProb.pi p).prob S = (p i).mass y
  have hprob : (FinProb.pi p).prob S =
      ∑ g : ∀ j, X j, if g i = y then ∏ j, (p j).mass (g j) else 0 := by
    unfold FinProb.prob
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g i = y <;> simp [hg, FinProb.pi_apply]
  have hsum_compl : (∑ h : H, ∏ j : {j : ι // j ≠ i}, (p j.1).mass (h j)) = 1 := by
    have h := Finset.prod_univ_sum
      (ι := {j : ι // j ≠ i})
      (t := fun j : {j : ι // j ≠ i} => (Finset.univ : Finset (X j.1)))
      (f := fun j x => (p j.1).mass x)
    rw [Fintype.piFinset_univ] at h
    have hleft : (∏ j : {j : ι // j ≠ i},
        (∑ x : X j.1, (p j.1).mass x)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      exact (p j.1).sum_mass
    rw [hleft] at h
    exact h.symm
  have hsum_equiv : (∑ g : ∀ j, X j,
        if g i = y then ∏ j, (p j).mass (g j) else 0) =
      ∑ x : X i × H,
        if x.1 = y then
          (p i).mass x.1 *
            ∏ j : {j : ι // j ≠ i}, (p j.1).mass (x.2 j)
        else 0 := by
    refine Fintype.sum_equiv (Equiv.piSplitAt i X) _ _ ?_
    intro g
    rw [Equiv.piSplitAt_apply]
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => (p j).mass (g j)) i]
  have hsum_prod : (∑ x : X i × H,
        if x.1 = y then
          (p i).mass x.1 *
            ∏ j : {j : ι // j ≠ i}, (p j.1).mass (x.2 j)
        else 0) = (p i).mass y := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ y' : X i,
        (∑ h : H,
          if y' = y then
            (p i).mass y' *
              ∏ j : {j : ι // j ≠ i}, (p j.1).mass (h j)
          else 0) =
        if y' = y then
          (p i).mass y' *
            (∑ h : H, ∏ j : {j : ι // j ≠ i}, (p j.1).mass (h j))
        else 0 := by
      intro y'
      by_cases hy : y' = y
      · subst y'
        simp [Finset.mul_sum]
      · simp [hy]
    simp_rw [hinner]
    rw [Fintype.sum_eq_single y]
    · simp [hsum_compl]
    · intro y' hy'
      simp [hy']
  calc
    (FinProb.pi p).prob S =
        ∑ g : ∀ j, X j, if g i = y then ∏ j, (p j).mass (g j) else 0 := hprob
    _ = ∑ x : X i × H,
        if x.1 = y then
          (p i).mass x.1 *
            ∏ j : {j : ι // j ≠ i}, (p j.1).mass (x.2 j)
        else 0 := hsum_equiv
    _ = (p i).mass y := hsum_prod

lemma map_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (p : FinProb α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  classical
  apply FinProb.ext
  intro c
  simp only [FinProb.map_apply]
  calc
    (∑ b : β, if g b = c then
        (∑ a : α, if f a = b then p.mass a else 0) else 0)
        = ∑ b : β, ∑ a : α,
            if g b = c then (if f a = b then p.mass a else 0) else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : g b = c <;> simp [hb]
    _ = ∑ a : α, ∑ b : β,
            if g b = c then (if f a = b then p.mass a else 0) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ a : α, if g (f a) = c then p.mass a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : g (f a) = c
          · rw [if_pos ha]
            rw [Fintype.sum_eq_single (f a)]
            · simp [ha]
            · intro b hb
              have hfab : f a ≠ b := hb.symm
              by_cases hgb : g b = c
              · simp [hgb, hfab]
              · simp [hgb]
          · rw [if_neg ha]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hgb : g b = c
            · have hfab : f a ≠ b := by
                intro h
                apply ha
                rw [h]
                exact hgb
              simp [hgb, hfab]
            · simp [hgb]

lemma pi_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p : ∀ i, FinProb (X i)) (i : ι) :
    (FinProb.pi p).map (fun g : ∀ j, X j => g i) = p i := by
  apply FinProb.ext
  intro y
  rw [← FinProb.prob_filter_eq_map_mass (FinProb.pi p) (fun g => g i) y]
  exact pi_marginal p i y

lemma map_inst_congr {α β : Type*} [Fintype α] [Fintype β]
    (d1 d2 : DecidableEq β) (f : α → β) (p : FinProb α) :
    @FinProb.map α β _ _ d1 f p = @FinProb.map α β _ _ d2 f p := by
  rw [Subsingleton.elim d1 d2]

end FinProb

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma rootLaw_map_blockEquiv (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) :
    (rt.rootLaw B hpos D K x).map
        (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) =
      FinProb.pi (rt.blockDist B hpos D K x) := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  apply FinProb.ext
  intro g
  have h1 : ((rt.rootLaw B hpos D K x).map e).mass g =
      (rt.rootLaw B hpos D K x).mass (e.symm g) :=
    FinProb.map_equiv_mass (rt.rootLaw B hpos D K x) e g
  have h2 : (rt.rootLaw B hpos D K x).mass (e.symm g) =
      (FinProb.pi (rt.blockDist B hpos D K x)).mass g := by
    unfold rootLaw
    have h3 : ((FinProb.pi (rt.blockDist B hpos D K x)).map e.symm).mass (e.symm g) =
        (FinProb.pi (rt.blockDist B hpos D K x)).mass
          ((e.symm).symm (e.symm g)) :=
      FinProb.map_equiv_mass (FinProb.pi (rt.blockDist B hpos D K x)) e.symm (e.symm g)
    rw [h3]
    simp [e]
  rw [h1, h2]

lemma rootLaw_block_prob (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (b0 : rt.BlockIndex D)
    (g0 : ↥(rt.rootBlockIndex D b0) → U) :
    (rt.rootLaw B hpos D K x).prob
        (Finset.univ.filter (fun w : ↥rt.R → U =>
          (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
            (rt.exists_unique_rootBlock D)) w b0 = g0)) =
      (rt.blockDist B hpos D K x b0).mass g0 := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  let eval_b0 : (∀ b : rt.BlockIndex D,
      ↥(rt.rootBlockIndex D b) → U) →
      ↥(rt.rootBlockIndex D b0) → U := fun g => g b0
  let coord : (↥rt.R → U) → (↥(rt.rootBlockIndex D b0) → U) :=
    fun w => e w b0
  have h1 : (rt.rootLaw B hpos D K x).prob
        (Finset.univ.filter (fun w : ↥rt.R → U => e w b0 = g0)) =
      ((rt.rootLaw B hpos D K x).map coord).mass g0 :=
    FinProb.prob_filter_eq_map_mass (rt.rootLaw B hpos D K x) coord g0
  have h2 : ((rt.rootLaw B hpos D K x).map coord).mass g0 =
      (((rt.rootLaw B hpos D K x).map e).map eval_b0).mass g0 := by
    have hcoord : coord = eval_b0 ∘ e := rfl
    rw [hcoord, ← FinProb.map_map (rt.rootLaw B hpos D K x) e eval_b0]
  have h3 : (((rt.rootLaw B hpos D K x).map e).map eval_b0).mass g0 =
      ((FinProb.pi (rt.blockDist B hpos D K x)).map eval_b0).mass g0 := by
    rw [rt.rootLaw_map_blockEquiv B hpos D K x]
  have h4 : ((FinProb.pi (rt.blockDist B hpos D K x)).map eval_b0).mass g0 =
      (rt.blockDist B hpos D K x b0).mass g0 := by
    dsimp only [eval_b0]
    convert congrArg (fun q => q.mass g0)
      (FinProb.pi_map_eval (p := rt.blockDist B hpos D K x) (i := b0)) using 1
    congr 1
    exact FinProb.map_inst_congr _ _ _ _
  exact h1.trans (h2.trans (h3.trans h4))

lemma phaseLaw_prob_X_and_block (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (S : Finset (↥rt.I → U)) (b0 : rt.BlockIndex D)
    (g0 : ↥(rt.rootBlockIndex D b0) → U) :
    (rt.innerPhaseLaw B hpos hE D K).prob
        (Finset.univ.filter (fun ω : rt.Sample U =>
          ω.1 ∈ S ∧
            (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
              (rt.exists_unique_rootBlock D)) ω.2 b0 = g0)) =
      ∑ x : ↥rt.I → U, if x ∈ S then
        (rt.innerLaw B hpos hE).mass x *
          (rt.blockDist B hpos D K x b0).mass g0
      else 0 := by
  classical
  let e := LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
    (rt.exists_unique_rootBlock D)
  let μ := rt.innerPhaseLaw B hpos hE D K
  change μ.prob (Finset.univ.filter (fun ω : rt.Sample U =>
      ω.1 ∈ S ∧ e ω.2 b0 = g0)) = _
  rw [FinProb.prob]
  change (∑ ω ∈ Finset.univ.filter (fun ω : rt.Sample U =>
      ω.1 ∈ S ∧ e ω.2 b0 = g0), μ.mass ω) = _
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hmass : ∀ (x : ↥rt.I → U) (w : ↥rt.R → U),
      μ.mass (x, w) =
        (rt.innerLaw B hpos hE).mass x *
          (rt.rootLaw B hpos D K x).mass w := by
    intro x w
    exact rt.phaseLaw_mass B hpos D K (rt.innerLaw B hpos hE) x w
  simp_rw [hmass]
  have hfactor : ∀ x : ↥rt.I → U,
      (∑ w : ↥rt.R → U,
        if x ∈ S ∧ e w b0 = g0 then
          (rt.innerLaw B hpos hE).mass x *
            (rt.rootLaw B hpos D K x).mass w
        else 0) =
      if x ∈ S then
        (rt.innerLaw B hpos hE).mass x *
          (rt.blockDist B hpos D K x b0).mass g0
      else 0 := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hx, true_and, if_true]
      have hconv : (∑ w : ↥rt.R → U,
          if e w b0 = g0 then
            (rt.innerLaw B hpos hE).mass x *
              (rt.rootLaw B hpos D K x).mass w
          else 0) =
          (rt.innerLaw B hpos hE).mass x *
            (∑ w : ↥rt.R → U,
              if e w b0 = g0 then (rt.rootLaw B hpos D K x).mass w else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : e w b0 = g0 <;> simp [hw]
      rw [hconv]
      congr 1
      have hprob := rt.rootLaw_block_prob B hpos D K x b0 g0
      rw [← hprob]
      unfold FinProb.prob
      rw [Finset.sum_filter]
    · simp [hx]
  simp_rw [hfactor]

end LeafRootedTree

end LeafCondition
