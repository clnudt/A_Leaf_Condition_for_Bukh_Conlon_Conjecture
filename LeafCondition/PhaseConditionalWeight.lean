import LeafCondition.PhaseNewWeights

/-! # Weighted fiber identities for conditional expectations

The event version `condExpect_map_fiber_identity` is upgraded from an
indicator `1_H` to an arbitrary weight `g`.  This is the form needed by the
accepted-measure kernel update, where the local weight is the conditional
expectation of the accepted density `1_H * acceptanceProduct`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

lemma prob_mul_condExpect {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s : Finset α) (g : α → ℝ) :
    p.prob s * p.condExpect s g = ∑ a ∈ s, p.mass a * g a := by
  classical
  by_cases hs : p.prob s = 0
  · have hzero : ∀ a ∈ s, p.mass a = 0 := by
      intro a ha
      have hle : p.mass a ≤ p.prob s := by
        have hsum : p.prob s = ∑ x ∈ s, p.mass x := rfl
        rw [hsum]
        exact Finset.single_le_sum (fun x _ => p.nonneg x) ha
      have hnonneg : 0 ≤ p.mass a := p.nonneg a
      linarith
    have hsum0 : (∑ a ∈ s, p.mass a * g a) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hzero a ha, zero_mul]
    rw [hsum0]
    have hcond : p.condExpect s g = 0 := by
      simp [FinProb.condExpect, hs]
    rw [hcond, mul_zero]
  · unfold FinProb.condExpect
    field_simp [hs]

lemma condExpect_le_one_of_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s : Finset α) {f : α → ℝ} (hf : ∀ a, f a ≤ 1) :
    p.condExpect s f ≤ 1 := by
  classical
  unfold FinProb.condExpect
  by_cases hs : p.prob s = 0
  · simp [hs]
  · have hspos : 0 < p.prob s :=
      lt_of_le_of_ne (p.prob_nonneg s) (Ne.symm hs)
    rw [div_le_one hspos]
    calc
      (∑ a ∈ s, p.mass a * f a) ≤ ∑ a ∈ s, p.mass a * 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (hf a) (p.nonneg a)
      _ = p.prob s := by
        simp [FinProb.prob]

lemma exists_mem_of_condExpect_pos {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (s : Finset α) {f : α → ℝ}
    (h : 0 < p.condExpect s f) : ∃ a ∈ s, 0 < p.mass a ∧ 0 < f a := by
  classical
  by_cases hprob : p.prob s = 0
  · have hzero : p.condExpect s f = 0 := by
      simp [FinProb.condExpect, hprob]
    linarith
  · have hprobpos : 0 < p.prob s :=
      lt_of_le_of_ne (p.prob_nonneg s) (Ne.symm hprob)
    have hsumpos : 0 < ∑ a ∈ s, p.mass a * f a := by
      by_contra hsum
      push_neg at hsum
      have hle : p.condExpect s f ≤ 0 := by
        unfold FinProb.condExpect
        exact div_nonpos_of_nonpos_of_nonneg hsum (le_of_lt hprobpos)
      linarith
    by_contra hno
    push_neg at hno
    have hsumle : (∑ a ∈ s, p.mass a * f a) ≤ 0 := by
      apply Finset.sum_nonpos
      intro a ha
      by_cases hm : p.mass a = 0
      · simp [hm]
      · have hmp : 0 < p.mass a :=
          lt_of_le_of_ne (p.nonneg a) (Ne.symm hm)
        have hf : f a ≤ 0 := hno a ha hmp
        exact mul_nonpos_of_nonneg_of_nonpos (p.nonneg a) hf
    linarith

lemma condExpect_map_fiber_identity_weight {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (C : α → β) (g : α → ℝ)
    (Sβ Aβ : Finset β) :
    (p.map C).condExpect Sβ
      (fun c => p.condExpect (coordFiber C c) g * (if c ∈ Aβ then 1 else 0))
    = p.condExpect (coordPreimage C Sβ)
      (fun a => g a * (if C a ∈ Aβ then 1 else 0)) := by
  classical
  let S := coordPreimage C Sβ
  let A := coordPreimage C Aβ
  let T := Sβ ∩ Aβ
  let q := p.map C
  by_cases hS : p.prob S = 0
  · have hqS : q.prob Sβ = 0 := by
      show (p.map C).prob Sβ = 0
      rw [FinProb.prob_map]
      exact hS
    rw [FinProb.condExpect_eq_zero_of_prob_eq_zero q Sβ _ hqS,
      FinProb.condExpect_eq_zero_of_prob_eq_zero p S _ hS]
  · have hqprob : q.prob Sβ = p.prob S := by
      show (p.map C).prob Sβ = p.prob S
      exact FinProb.prob_map p C Sβ
    have hqmass : ∀ c : β, q.mass c = p.prob (coordFiber C c) := by
      intro c
      show (p.map C).mass c = p.prob (coordFiber C c)
      rw [FinProb.map_apply, FinProb.prob]
      simp [coordFiber, Finset.sum_filter]
    have hnum : (∑ c ∈ Sβ, q.mass c *
        (p.condExpect (coordFiber C c) g * (if c ∈ Aβ then 1 else 0)))
        = ∑ a ∈ S ∩ A, p.mass a * g a := by
      calc
        (∑ c ∈ Sβ, q.mass c *
            (p.condExpect (coordFiber C c) g * (if c ∈ Aβ then 1 else 0)))
            = ∑ c ∈ Sβ,
                (∑ a ∈ coordFiber C c, p.mass a * g a) *
                  (if c ∈ Aβ then 1 else 0) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [hqmass c, ← prob_mul_condExpect p (coordFiber C c) g]
                ring
        _ = ∑ c ∈ T, ∑ a ∈ coordFiber C c, p.mass a * g a := by
                have hiter : (∑ c ∈ Sβ,
                    (∑ a ∈ coordFiber C c, p.mass a * g a) *
                      (if c ∈ Aβ then 1 else 0))
                    = ∑ c ∈ Sβ,
                      if c ∈ Aβ then (∑ a ∈ coordFiber C c, p.mass a * g a) else 0 := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  by_cases hc : c ∈ Aβ <;> simp [hc, mul_assoc]
                rw [hiter, ← Finset.sum_filter]
                have hset : Sβ.filter (fun c => c ∈ Aβ) = T := by
                  ext c
                  simp [T, Finset.mem_inter]
                rw [hset]
        _ = ∑ a ∈ S ∩ A, p.mass a * g a := by
                have hTsum : (∑ c ∈ T, ∑ a ∈ coordFiber C c, p.mass a * g a)
                    = ∑ a ∈ coordPreimage C T, p.mass a * g a := by
                  have hfib := Finset.sum_fiberwise (coordPreimage C T) C
                    (fun a => p.mass a * g a)
                  rw [← hfib]
                  have hpoint : ∀ c,
                      (∑ a ∈ (coordPreimage C T).filter (fun a => C a = c),
                        p.mass a * g a) =
                      if c ∈ T then
                        (∑ a ∈ coordFiber C c, p.mass a * g a) else 0 := by
                    intro c
                    by_cases hc : c ∈ T
                    · rw [if_pos hc]
                      congr 1
                      ext a
                      constructor
                      · intro ha
                        simp only [Finset.mem_filter, coordFiber, coordPreimage,
                          Finset.mem_univ, true_and] at ha ⊢
                        exact ha.2
                      · intro ha
                        simp only [Finset.mem_filter, coordFiber, coordPreimage,
                          Finset.mem_univ, true_and] at ha ⊢
                        exact ⟨by rw [ha]; exact hc, ha⟩
                    · rw [if_neg hc]
                      have hempty : (coordPreimage C T).filter
                          (fun a => C a = c) = ∅ := by
                        ext a
                        simp only [Finset.mem_filter, coordPreimage, Finset.mem_univ,
                          true_and, Finset.notMem_empty, iff_false]
                        intro ha
                        exact hc (by rw [← ha.2]; exact ha.1)
                      rw [hempty]
                      simp
                  rw [Finset.sum_congr rfl (fun c _ => hpoint c)]
                  rw [← Finset.sum_filter]
                  simp
                have hpre : coordPreimage C T = S ∩ A := by
                  ext a
                  simp [S, A, T, coordPreimage, Finset.mem_inter, and_assoc]
                rw [hTsum, hpre]
    have hnumR : (∑ a ∈ S, p.mass a *
        (g a * (if C a ∈ Aβ then 1 else 0)))
        = ∑ a ∈ S ∩ A, p.mass a * g a := by
      have hset : S ∩ A = S.filter (fun a => C a ∈ Aβ) := by
        ext a
        simp [S, A, coordPreimage, Finset.mem_inter, Finset.mem_filter, and_assoc]
      rw [hset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : C a ∈ Aβ
      · simp [h, mul_assoc]
      · simp [h]
    change (∑ c ∈ Sβ, q.mass c *
        (p.condExpect (coordFiber C c) g * (if c ∈ Aβ then 1 else 0))) /
        q.prob Sβ
      = (∑ a ∈ S, p.mass a *
          (g a * (if C a ∈ Aβ then 1 else 0))) / p.prob S
    rw [hqprob, hnum, hnumR]

lemma condExpect_two_law_fiber_identity_weight {α α' β : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β]
    (p : FinProb α) (p' : FinProb α') (C : α → β) (C' : α' → β)
    (hC : p'.map C' = p.map C) (g : α → ℝ) (Sβ Aβ : Finset β) :
    p'.condExpect (coordPreimage C' Sβ)
      (fun a' => p.condExpect (coordFiber C (C' a')) g *
        (if C' a' ∈ Aβ then 1 else 0))
    = p.condExpect (coordPreimage C Sβ)
      (fun a => g a * (if C a ∈ Aβ then 1 else 0)) := by
  classical
  rw [show coordPreimage C' Sβ =
      Finset.univ.filter (fun a' => C' a' ∈ Sβ) from rfl]
  rw [FinProb.condExpect_map_preimage p' C' Sβ
    (fun c => p.condExpect (coordFiber C c) g * (if c ∈ Aβ then 1 else 0))]
  rw [hC]
  exact condExpect_map_fiber_identity_weight p C g Sβ Aβ

end LeafCondition
