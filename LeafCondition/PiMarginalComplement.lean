import LeafCondition.PhaseMarginal
import Mathlib

/-!
# Complement marginals of a finite product measure

We split off two coordinates from a finite product distribution and compute
the probability of a cylinder set fixing all remaining coordinates.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace FinProb

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ k, Fintype (X k)]

noncomputable def piSplit₂ {i j : ι} (hij : i ≠ j) :
    ((k : ι) → X k) ≃
      X i × X j × ((k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) where
  toFun f := (f i, f j, fun k => f k.1)
  invFun p := fun k =>
    if h1 : k = i then
      h1.symm ▸ p.1
    else if h2 : k = j then
      h2.symm ▸ p.2.1
    else
      p.2.2 ⟨k, h1, h2⟩
  left_inv f := by
    funext k
    by_cases h1 : k = i
    · subst h1
      simp
    · by_cases h2 : k = j
      · subst h2
        simp [h1]
      · simp [h1, h2]
  right_inv p := by
    rcases p with ⟨a, b, g⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · have hji : j ≠ i := hij.symm
      simp [hji]
    · funext k
      have hki : k.1 ≠ i := k.2.1
      have hkj : k.1 ≠ j := k.2.2
      simp [hki, hkj]

lemma piSplit₂_apply {i j : ι} (hij : i ≠ j) (f : (k : ι) → X k) :
    piSplit₂ (X := X) hij f =
      (f i, f j, fun k : {k : ι // k ≠ i ∧ k ≠ j} => f k.1) := rfl

noncomputable def subtypeNeNeEquiv {i j : ι} (hij : i ≠ j) :
    {k : {k : ι // k ≠ i} // k ≠ (⟨j, hij.symm⟩ : {k : ι // k ≠ i})} ≃
      {k : ι // k ≠ i ∧ k ≠ j} where
  toFun k := ⟨k.1.1, k.1.2, fun h => k.2 (Subtype.ext h)⟩
  invFun k := ⟨⟨k.1, k.2.1⟩, fun h => k.2.2 (congrArg Subtype.val h)⟩
  left_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv k := by
    apply Subtype.ext
    rfl

lemma prod_split_two (p : ∀ k, FinProb (X k)) {i j : ι} (hij : i ≠ j)
    (f : (k : ι) → X k) :
    (∏ k, (p k).mass (f k)) =
      (p i).mass (f i) * (p j).mass (f j) *
        ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, (p k.1).mass (f k.1) := by
  classical
  let f1 : ι → ℝ := fun k => (p k).mass (f k)
  rw [Fintype.prod_eq_mul_prod_subtype_ne (f := f1) i]
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (f := fun k : {k : ι // k ≠ i} => f1 k.1) ⟨j, hij.symm⟩]
  have hdouble :
      (∏ k : {k : {k : ι // k ≠ i} // k ≠ ⟨j, hij.symm⟩}, f1 k.1.1) =
        ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, f1 k.1 := by
    exact Fintype.prod_equiv (subtypeNeNeEquiv hij)
      (fun k => f1 k.1.1) (fun k => f1 k.1) (fun k => rfl)
  rw [hdouble]
  simp only [f1]
  ring

lemma pi_marginal_complement_two (p : ∀ k, FinProb (X k)) {i j : ι} (hij : i ≠ j)
    (g : (k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) :
    (FinProb.pi p).prob
      (Finset.univ.filter (fun f : (k : ι) → X k =>
        ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, f k.1 = g k)) =
      ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, (p k.1).mass (g k) := by
  classical
  let J := {k : ι // k ≠ i ∧ k ≠ j}
  let C := Finset.univ.filter (fun f : (k : ι) → X k =>
    ∀ k : J, f k.1 = g k)
  change (FinProb.pi p).prob C = ∏ k : J, (p k.1).mass (g k)
  rw [FinProb.prob, Finset.sum_filter]
  simp only [FinProb.pi_apply]
  have hsum_prod :
      (∑ f : (k : ι) → X k,
        if (∀ k : J, f k.1 = g k) then ∏ k, (p k).mass (f k) else 0) =
      ∑ x : X i × X j × ((k : J) → X k.1),
        if x.2.2 = g then (p i).mass x.1 * (p j).mass x.2.1 *
          ∏ k : J, (p k.1).mass (x.2.2 k) else 0 := by
    refine Fintype.sum_equiv (piSplit₂ (X := X) hij)
      (fun f : (k : ι) → X k =>
        if (∀ k : J, f k.1 = g k) then ∏ k, (p k).mass (f k) else 0)
      (fun x : X i × X j × ((k : J) → X k.1) =>
        if x.2.2 = g then (p i).mass x.1 * (p j).mass x.2.1 *
          ∏ k : J, (p k.1).mass (x.2.2 k) else 0)
      ?_
    intro f
    rw [piSplit₂_apply hij f]
    by_cases hf : (∀ k : J, f k.1 = g k)
    · have hg' : (fun k : J => f k.1) = g := funext hf
      have hprod := prod_split_two p hij f
      rw [if_pos hf, if_pos hg', hprod]
    · have hg' : (fun k : J => f k.1) ≠ g := by
        intro h
        exact hf (fun k => congrFun h k)
      rw [if_neg hf, if_neg hg']
  have hsum : (∑ f : (k : ι) → X k,
        if (∀ k : J, f k.1 = g k) then ∏ k, (p k).mass (f k) else 0) =
      ∑ a : X i, ∑ b : X j, ∑ g' : (k : J) → X k.1,
        if g' = g then (p i).mass a * (p j).mass b *
          ∏ k : J, (p k.1).mass (g' k) else 0 := by
    rw [hsum_prod]
    simp_rw [Fintype.sum_prod_type]
  rw [hsum]
  have hinner : ∀ g' : (k : J) → X k.1,
      (∑ a : X i, ∑ b : X j,
        (p i).mass a * (p j).mass b *
          ∏ k : J, (p k.1).mass (g' k)) =
        ∏ k : J, (p k.1).mass (g' k) := by
    intro g'
    let C' : ℝ := ∏ k : J, (p k.1).mass (g' k)
    calc
      (∑ a : X i, ∑ b : X j,
          (p i).mass a * (p j).mass b * C')
          = ∑ a : X i, (p i).mass a *
              ((∑ b : X j, (p j).mass b) * C') := by
            apply Finset.sum_congr rfl
            intro a _
            calc
              (∑ b : X j, (p i).mass a * (p j).mass b * C')
                  = ∑ b : X j,
                      (p i).mass a * ((p j).mass b * C') := by
                    apply Finset.sum_congr rfl
                    intro b _
                    ring
              _ = (p i).mass a *
                    (∑ b : X j, (p j).mass b * C') := by
                    rw [Finset.mul_sum]
              _ = (p i).mass a *
                    ((∑ b : X j, (p j).mass b) * C') := by
                    rw [Finset.sum_mul]
      _ = (∑ a : X i, (p i).mass a) *
            ((∑ b : X j, (p j).mass b) * C') := by
            rw [← Finset.sum_mul]
      _ = 1 * 1 * C' := by
            rw [(p i).sum_mass, (p j).sum_mass]
            ring
      _ = C' := by ring
  have hswap : (∑ a : X i, ∑ b : X j, ∑ g' : (k : J) → X k.1,
        if g' = g then (p i).mass a * (p j).mass b *
          ∏ k : J, (p k.1).mass (g' k) else 0) =
      ∑ g' : (k : J) → X k.1, ∑ a : X i, ∑ b : X j,
        if g' = g then (p i).mass a * (p j).mass b *
          ∏ k : J, (p k.1).mass (g' k) else 0 := by
    calc
      (∑ a : X i, ∑ b : X j, ∑ g' : (k : J) → X k.1,
          if g' = g then (p i).mass a * (p j).mass b *
            ∏ k : J, (p k.1).mass (g' k) else 0)
          = ∑ a : X i, ∑ g' : (k : J) → X k.1, ∑ b : X j,
              if g' = g then (p i).mass a * (p j).mass b *
                ∏ k : J, (p k.1).mass (g' k) else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
      _ = ∑ g' : (k : J) → X k.1, ∑ a : X i, ∑ b : X j,
              if g' = g then (p i).mass a * (p j).mass b *
                ∏ k : J, (p k.1).mass (g' k) else 0 := by
            rw [Finset.sum_comm]
  rw [hswap]
  have hif : ∀ g' : (k : J) → X k.1,
      (∑ a : X i, ∑ b : X j,
        if g' = g then (p i).mass a * (p j).mass b *
          ∏ k : J, (p k.1).mass (g' k) else 0) =
        if g' = g then ∏ k : J, (p k.1).mass (g' k) else 0 := by
    intro g'
    by_cases h : g' = g
    · rw [h]
      have hcond : (g = g) = True := eq_true rfl
      simp only [hcond, if_true]
      exact hinner g
    · simp only [if_neg h]
      simp
  simp_rw [hif]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter
      (fun g' : (k : J) → X k.1 => g' = g) = {g} := by
    ext g'
    simp
  rw [hset]
  simp

lemma pi_mass_piSplit₂_symm (p : ∀ k, FinProb (X k)) {i j : ι} (hij : i ≠ j)
    (a : X i) (b : X j)
    (g : (k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) :
    (FinProb.pi p).mass ((piSplit₂ (X := X) hij).symm (a, b, g)) =
      (p i).mass a * (p j).mass b *
        (FinProb.pi (fun k : {k : ι // k ≠ i ∧ k ≠ j} => p k.1)).mass g := by
  classical
  let f : (k : ι) → X k := (piSplit₂ (X := X) hij).symm (a, b, g)
  have hf : piSplit₂ (X := X) hij f = (a, b, g) :=
    Equiv.apply_symm_apply (piSplit₂ (X := X) hij) (a, b, g)
  have hf' : (f i, f j, fun k : {k : ι // k ≠ i ∧ k ≠ j} => f k.1) = (a, b, g) := by
    have h := hf
    rw [piSplit₂_apply hij f] at h
    exact h
  have hfi : f i = a := by
    have := congrArg (fun x : X i × X j ×
      ((k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) => x.1) hf'
    simpa using this
  have hfj : f j = b := by
    have := congrArg (fun x : X i × X j ×
      ((k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) => x.2.1) hf'
    simpa using this
  have hfg : (fun k : {k : ι // k ≠ i ∧ k ≠ j} => f k.1) = g := by
    have := congrArg (fun x : X i × X j ×
      ((k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) => x.2.2) hf'
    simpa using this
  rw [FinProb.pi_apply, prod_split_two p hij f, hfi, hfj]
  rw [FinProb.pi_apply]
  apply congrArg (fun x => (p i).mass a * (p j).mass b * x)
  apply Finset.prod_congr rfl
  intro k _
  rw [congrFun hfg k]

lemma pi_sum_complement (p : ∀ k, FinProb (X k)) {i j : ι} (hij : i ≠ j)
    (F : ((k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1) → ℝ) :
    (∑ f : (k : ι) → X k,
        (FinProb.pi p).mass f *
          F (fun k : {k : ι // k ≠ i ∧ k ≠ j} => f k.1)) =
      ∑ g : (k : {k : ι // k ≠ i ∧ k ≠ j}) → X k.1,
        (FinProb.pi (fun k : {k : ι // k ≠ i ∧ k ≠ j} => p k.1)).mass g * F g := by
  classical
  let J := {k : ι // k ≠ i ∧ k ≠ j}
  let e := piSplit₂ (X := X) hij
  let P := FinProb.pi p
  let Pc := FinProb.pi (fun k : J => p k.1)
  have hreindex :
      (∑ f : (k : ι) → X k, P.mass f * F (fun k : J => f k.1)) =
        ∑ x : X i × X j × ((k : J) → X k.1),
          P.mass (e.symm x) * F x.2.2 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro f
    have hf : e f = (f i, f j, fun k : J => f k.1) := by
      simpa [e] using piSplit₂_apply hij f
    rw [e.symm_apply_apply, hf]
  have hprod_sum :
      (∑ x : X i × X j × ((k : J) → X k.1),
          P.mass (e.symm x) * F x.2.2) =
        ∑ a : X i, ∑ b : X j, ∑ g : (k : J) → X k.1,
          P.mass (e.symm (a, b, g)) * F g := by
    simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : X i) (b : X j) (g : (k : J) → X k.1),
      P.mass (e.symm (a, b, g)) * F g =
        (p i).mass a * (p j).mass b * (Pc.mass g * F g) := by
    intro a b g
    have hm : P.mass (e.symm (a, b, g)) =
        (p i).mass a * (p j).mass b * Pc.mass g := by
      simpa [P, Pc, e] using pi_mass_piSplit₂_symm p hij a b g
    rw [hm]
    ring
  have hfactor :
      (∑ a : X i, ∑ b : X j, ∑ g : (k : J) → X k.1,
          (p i).mass a * (p j).mass b * (Pc.mass g * F g)) =
        (∑ a : X i, (p i).mass a) * ((∑ b : X j, (p j).mass b) *
          (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
    have h1 : ∀ a : X i,
        (∑ b : X j, ∑ g : (k : J) → X k.1,
          (p i).mass a * (p j).mass b * (Pc.mass g * F g)) =
        (p i).mass a * ((∑ b : X j, (p j).mass b) *
          (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
      intro a
      have hb : ∀ b : X j,
          (∑ g : (k : J) → X k.1,
            (p i).mass a * (p j).mass b * (Pc.mass g * F g)) =
          (p i).mass a * ((p j).mass b *
            (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
        intro b
        rw [← Finset.mul_sum]
        ring
      calc
        (∑ b : X j, ∑ g : (k : J) → X k.1,
            (p i).mass a * (p j).mass b * (Pc.mass g * F g))
            = ∑ b : X j, (p i).mass a * ((p j).mass b *
                (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
              apply Finset.sum_congr rfl
              intro b _
              exact hb b
        _ = (p i).mass a * ((∑ b : X j, (p j).mass b) *
              (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
              rw [← Finset.mul_sum]
              rw [← Finset.sum_mul]
    calc
      (∑ a : X i, ∑ b : X j, ∑ g : (k : J) → X k.1,
          (p i).mass a * (p j).mass b * (Pc.mass g * F g))
          = ∑ a : X i, (p i).mass a * ((∑ b : X j, (p j).mass b) *
              (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact h1 a
      _ = (∑ a : X i, (p i).mass a) * ((∑ b : X j, (p j).mass b) *
            (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := by
            rw [← Finset.sum_mul]
  calc
    (∑ f : (k : ι) → X k, P.mass f * F (fun k : J => f k.1))
        = ∑ x : X i × X j × ((k : J) → X k.1),
            P.mass (e.symm x) * F x.2.2 := hreindex
    _ = ∑ a : X i, ∑ b : X j, ∑ g : (k : J) → X k.1,
          P.mass (e.symm (a, b, g)) * F g := hprod_sum
    _ = ∑ a : X i, ∑ b : X j, ∑ g : (k : J) → X k.1,
          (p i).mass a * (p j).mass b * (Pc.mass g * F g) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro g _
          exact hterm a b g
    _ = (∑ a : X i, (p i).mass a) * ((∑ b : X j, (p j).mass b) *
          (∑ g : (k : J) → X k.1, Pc.mass g * F g)) := hfactor
    _ = ∑ g : (k : J) → X k.1, Pc.mass g * F g := by
          rw [(p i).sum_mass, (p j).sum_mass]
          ring
    _ = ∑ g : (k : J) → X k.1, Pc.mass g * F g := rfl

end FinProb

end LeafCondition
