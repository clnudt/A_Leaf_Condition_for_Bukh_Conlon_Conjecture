import LeafCondition.Prob

/-!
# Extra finite-probability lemmas

Elementary conditioning and pushforward identities used in the probabilistic
part of the argument.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

namespace FinProb

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[ext] lemma ext {p q : FinProb α} (h : ∀ a, p.mass a = q.mass a) : p = q := by
  cases p with
  | mk pm pn ps =>
    cases q with
    | mk qm qn qs =>
      simp only at h
      congr
      exact funext h

lemma cond_prob [DecidableEq α] (p : FinProb α) (s t : Finset α)
    (hs : 0 < p.prob s) :
    (p.cond s hs).prob t = p.prob (s ∩ t) / p.prob s := by
  classical
  calc
    (p.cond s hs).prob t = ∑ a ∈ t, (p.cond s hs).mass a := rfl
    _ = ∑ a ∈ t, (if a ∈ s then p.mass a / p.prob s else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [cond_apply]
    _ = ∑ a ∈ t ∩ s, p.mass a / p.prob s := by
          rw [Finset.sum_ite_mem]
    _ = ∑ a ∈ s ∩ t, p.mass a / p.prob s := by
          rw [Finset.inter_comm]
    _ = (∑ a ∈ s ∩ t, p.mass a) / p.prob s := by
          rw [Finset.sum_div]
    _ = p.prob (s ∩ t) / p.prob s := rfl

lemma prob_map [DecidableEq β] (p : FinProb α) (f : α → β) (t : Finset β) :
    (p.map f).prob t = p.prob (Finset.univ.filter (fun a => f a ∈ t)) := by
  classical
  unfold prob
  calc
    (∑ b ∈ t, (p.map f).mass b)
        = ∑ b ∈ t, ∑ a, (if f a = b then p.mass a else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rfl
    _ = ∑ a, ∑ b ∈ t, (if f a = b then p.mass a else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ a, (if f a ∈ t then p.mass a else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [eq_comm, Finset.sum_ite_eq']
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a ∈ t), p.mass a := by
            rw [Finset.sum_filter]

lemma prob_filter_eq_map_mass [DecidableEq β] (p : FinProb α) (f : α → β) (b : β) :
    p.prob (Finset.univ.filter (fun a => f a = b)) = (p.map f).mass b := by
  have h := prob_map p f ({b} : Finset β)
  have hset : (Finset.univ.filter (fun a => f a = b)) =
      (Finset.univ.filter (fun a => f a ∈ ({b} : Finset β))) := by
    ext a
    simp
  calc
    p.prob (Finset.univ.filter (fun a => f a = b))
        = p.prob (Finset.univ.filter (fun a => f a ∈ ({b} : Finset β))) := by rw [hset]
    _ = (p.map f).prob {b} := h.symm
    _ = (p.map f).mass b := by simp [FinProb.prob]

lemma prob_le_card_mul (p : FinProb α) (s : Finset α) {c : ℝ}
    (h : ∀ a ∈ s, p.mass a ≤ c) :
    p.prob s ≤ (s.card : ℝ) * c := by
  rw [FinProb.prob]
  calc
    (∑ a ∈ s, p.mass a) ≤ ∑ _a ∈ s, c := Finset.sum_le_sum h
    _ = (s.card : ℝ) * c := by
      rw [Finset.sum_const, nsmul_eq_mul]

lemma bind_map_left [DecidableEq β] [DecidableEq γ] (p : FinProb α) (f : α → β)
    (K : β → FinProb γ) :
    (p.map f).bind K = p.bind (fun a => K (f a)) := by
  ext c
  simp [bind_apply, map_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]

lemma map_bind (p : FinProb α) (K : α → FinProb β) [DecidableEq γ] (g : β → γ) :
    (p.bind K).map g = p.bind (fun a => (K a).map g) := by
  ext c
  calc
    ((p.bind K).map g).mass c
        = ∑ b, if g b = c then ∑ a, p.mass a * (K a).mass b else 0 := by
            simp [map_apply, bind_apply]
    _ = ∑ b, ∑ a, if g b = c then p.mass a * (K a).mass b else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h : g b = c <;> simp [h]
    _ = ∑ a, ∑ b, if g b = c then p.mass a * (K a).mass b else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ a, p.mass a * ∑ b, if g b = c then (K a).mass b else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h : g b = c <;> simp [h]
    _ = (p.bind (fun a => (K a).map g)).mass c := by
            simp [bind_apply, map_apply]

lemma map_const_mass {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (p : FinProb α) (y b : β) :
    (p.map (fun _ : α => y)).mass b = if y = b then 1 else 0 := by
  classical
  by_cases h : y = b
  · subst h
    simp [FinProb.map_apply, p.sum_mass]
  · simp [FinProb.map_apply, h]

lemma bind_map_const {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : FinProb α) (K : α → FinProb β)
    (h : α → γ) :
    p.bind (fun a => (K a).map (fun _ : β => h a)) = p.map h := by
  classical
  rw [FinProb.mk.injEq]
  funext c
  rw [FinProb.bind_apply, FinProb.map_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hconst : ((K a).map (fun _ : β => h a)).mass c =
      if h a = c then 1 else 0 := by
    rw [FinProb.map_apply]
    by_cases hc : h a = c
    · simp [hc, (K a).sum_mass]
    · simp [hc]
  rw [hconst]
  by_cases hc : h a = c <;> simp [hc]

lemma bind_congr (p : FinProb α) (K K' : α → FinProb β)
    (h : ∀ a, K a = K' a) :
    p.bind K = p.bind K' := by
  classical
  rw [FinProb.mk.injEq]
  funext b
  rw [FinProb.bind_apply, FinProb.bind_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]

lemma map_congr [DecidableEq β] {f g : α → β}
    (h : ∀ a, f a = g a) (p : FinProb α) :
    p.map f = p.map g := by
  classical
  rw [FinProb.mk.injEq]
  funext b
  rw [FinProb.map_apply, FinProb.map_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]

lemma bind_pure [DecidableEq β] (p : FinProb α) (f : α → β) :
    p.bind (fun a => pure (f a)) = p.map f := by
  classical
  rw [FinProb.mk.injEq]
  funext b
  rw [FinProb.bind_apply, FinProb.map_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FinProb.pure_apply]
  by_cases h : f a = b
  · rw [h]
    simp
  · have h' : ¬ b = f a := fun hb => h hb.symm
    simp [h, h']

@[simp] lemma map_id [DecidableEq α] (p : FinProb α) : p.map id = p := by
  classical
  rw [FinProb.mk.injEq]
  funext b
  rw [FinProb.map_apply]
  simp

lemma bind_pure_id [DecidableEq α] (p : FinProb α) :
    p.bind (fun a => FinProb.pure a) = p := by
  rw [FinProb.bind_pure]
  exact FinProb.map_id p

lemma bind_mass_le (p : FinProb α) (K : α → FinProb β) {c : ℝ}
    (hK : ∀ (a : α) (b : β), (K a).mass b ≤ c) (b : β) :
    (p.bind K).mass b ≤ c := by
  rw [bind_apply]
  calc
    (∑ a, p.mass a * (K a).mass b) ≤ ∑ a, p.mass a * c := by
      refine Finset.sum_le_sum fun a _ => ?_
      exact mul_le_mul_of_nonneg_left (hK a b) (p.nonneg a)
    _ = c := by
      rw [← Finset.sum_mul, p.sum_mass, one_mul]

lemma condExpectOn_eq [DecidableEq α] [DecidableEq β] (p : FinProb α)
    (Y : α → β) (h : α → ℝ) (b : β) :
    p.condExpectOn Y h b =
      (∑ a ∈ Finset.univ.filter (fun a => Y a = b), p.mass a * h a) /
        p.prob (Finset.univ.filter (fun a => Y a = b)) := rfl

lemma condExpectOn_nonneg [DecidableEq α] [DecidableEq β] (p : FinProb α)
    (Y : α → β) (h : α → ℝ) (hh : ∀ a, 0 ≤ h a) (b : β) :
    0 ≤ p.condExpectOn Y h b := by
  rw [condExpectOn_eq]
  refine div_nonneg ?_ (p.prob_nonneg _)
  refine Finset.sum_nonneg fun a _ => ?_
  exact mul_nonneg (p.nonneg a) (hh a)

lemma condExpectOn_add [DecidableEq α] [DecidableEq β] (p : FinProb α)
    (Y : α → β) (f g : α → ℝ) (b : β) :
    p.condExpectOn Y (fun a => f a + g a) b =
      p.condExpectOn Y f b + p.condExpectOn Y g b := by
  simp only [condExpectOn, condExpect]
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma condExpectOn_smul [DecidableEq α] [DecidableEq β] (p : FinProb α)
    (Y : α → β) (c : ℝ) (f : α → ℝ) (b : β) :
    p.condExpectOn Y (fun a => c * f a) b =
      c * p.condExpectOn Y f b := by
  simp only [condExpectOn, condExpect]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma condExpectOn_mono [DecidableEq α] [DecidableEq β] (p : FinProb α)
    (Y : α → β) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) (b : β) :
    p.condExpectOn Y f b ≤ p.condExpectOn Y g b := by
  rw [condExpectOn_eq, condExpectOn_eq]
  by_cases hden : p.prob (Finset.univ.filter (fun a => Y a = b)) = 0
  · simp [hden]
  · have hdenpos : 0 < p.prob (Finset.univ.filter (fun a => Y a = b)) :=
      lt_of_le_of_ne (p.prob_nonneg _) (Ne.symm hden)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hdenpos)
    refine Finset.sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

lemma expect_map [DecidableEq β] (p : FinProb α) (f : α → β) (g : β → ℝ) :
    (p.map f).expect g = p.expect (fun a => g (f a)) := by
  classical
  unfold FinProb.expect
  calc
    (∑ b, (p.map f).mass b * g b)
        = ∑ b, (∑ a, if f a = b then p.mass a else 0) * g b := rfl
    _ = ∑ b, ∑ a, (if f a = b then p.mass a else 0) * g b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ a, ∑ b, (if f a = b then p.mass a else 0) * g b := by
          rw [Finset.sum_comm]
    _ = ∑ a, p.mass a * g (f a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (f a)]
          · simp
          · intro b _ hb
            have hne : f a ≠ b := fun h => hb h.symm
            simp [hne]
          · intro h
            exact (h (Finset.mem_univ _)).elim

lemma map_mass_eq_prob_fiber [DecidableEq β]
    (p : FinProb α) (f : α → β) (b : β) :
    (p.map f).mass b = p.prob (Finset.univ.filter (fun a => f a = b)) := by
  classical
  rw [FinProb.map_apply, FinProb.prob, Finset.sum_filter]

lemma expect_eq_sum_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : FinProb α) (W : α → ι) (F : ι → ℝ) :
    p.expect (fun a => F (W a)) =
      ∑ i : ι, p.prob (Finset.univ.filter (fun a => W a = i)) * F i := by
  classical
  calc
    p.expect (fun a => F (W a)) = ∑ a, p.mass a * F (W a) := rfl
    _ = ∑ i : ι, ∑ a ∈ Finset.univ.filter (fun a => W a = i),
          p.mass a * F (W a) := by
          rw [Finset.sum_fiberwise]
    _ = ∑ i : ι, ∑ a ∈ Finset.univ.filter (fun a => W a = i), p.mass a * F i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ i : ι, p.prob (Finset.univ.filter (fun a => W a = i)) * F i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [FinProb.prob, Finset.sum_mul]

lemma prob_gt_le_expect_div (p : FinProb α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {δ : ℝ} (hδ : 0 < δ) :
    p.prob (Finset.univ.filter (fun a => δ ≤ f a)) ≤ p.expect f / δ := by
  classical
  let S := Finset.univ.filter (fun a => δ ≤ f a)
  have h2 : ∑ a ∈ S, p.mass a ≤ ∑ a ∈ S, p.mass a * f a / δ := by
    apply Finset.sum_le_sum
    intro a ha
    have hfa : δ ≤ f a := (Finset.mem_filter.mp ha).2
    have hm : 0 ≤ p.mass a := p.nonneg a
    rw [le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hfa hm
  have h3 : ∑ a ∈ S, p.mass a * f a / δ ≤ ∑ a, p.mass a * f a / δ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro a _ _
    exact div_nonneg (mul_nonneg (p.nonneg a) (hf a)) (le_of_lt hδ)
  have h4 : ∑ a, p.mass a * f a / δ = p.expect f / δ := by
    rw [FinProb.expect, Finset.sum_div]
  calc
    p.prob S = ∑ a ∈ S, p.mass a := rfl
    _ ≤ ∑ a ∈ S, p.mass a * f a / δ := h2
    _ ≤ ∑ a, p.mass a * f a / δ := h3
    _ = p.expect f / δ := h4

lemma prob_union_le_extra [DecidableEq α] (p : FinProb α) (s t : Finset α) :
    p.prob (s ∪ t) ≤ p.prob s + p.prob t := by
  classical
  have hdisj : Disjoint s (t \ s) := by
    rw [Finset.disjoint_left]
    intro a ha has
    exact (Finset.mem_sdiff.mp has).2 ha
  have hunion : s ∪ t = s ∪ (t \ s) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion, prob_union_of_disjoint p hdisj]
  exact add_le_add le_rfl (p.prob_mono Finset.sdiff_subset)

lemma prob_biUnion_le {ι : Type*} [DecidableEq ι] [DecidableEq α]
    (p : FinProb α) (s : Finset ι) (f : ι → Finset α) :
    p.prob (s.biUnion f) ≤ ∑ i ∈ s, p.prob (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert]
      calc
        p.prob (f a ∪ s.biUnion f) ≤ p.prob (f a) + p.prob (s.biUnion f) :=
          prob_union_le_extra p _ _
        _ ≤ p.prob (f a) + ∑ i ∈ s, p.prob (f i) := add_le_add le_rfl ih
        _ = ∑ i ∈ insert a s, p.prob (f i) := by rw [Finset.sum_insert ha]

lemma expect_indicator_comp [DecidableEq β] (p : FinProb α) (W : α → β)
    (S : Finset β) :
    p.expect (fun a => if W a ∈ S then (1 : ℝ) else 0)
      = p.prob (Finset.univ.filter (fun a => W a ∈ S)) := by
  classical
  unfold FinProb.expect FinProb.prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : W a ∈ S <;> simp [h]

lemma prob_preimage_eq_map_prob [DecidableEq β] (p : FinProb α) (f : α → β)
    (S : Finset β) :
    p.prob (Finset.univ.filter (fun a => f a ∈ S)) = (p.map f).prob S := by
  classical
  calc
    p.prob (Finset.univ.filter (fun a => f a ∈ S))
        = ∑ a, if f a ∈ S then p.mass a else 0 := by
          rw [FinProb.prob, Finset.sum_filter]
    _ = ∑ a, ∑ b ∈ S, if f a = b then p.mass a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : f a ∈ S <;> simp [h]
    _ = ∑ b ∈ S, ∑ a, if f a = b then p.mass a else 0 := Finset.sum_comm
    _ = ∑ b ∈ S, (p.map f).mass b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [FinProb.map_apply]
    _ = (p.map f).prob S := by rw [FinProb.prob]

lemma condExpect_eq_zero_of_prob_eq_zero [DecidableEq α] (p : FinProb α)
    (s : Finset α) (f : α → ℝ) (h : p.prob s = 0) :
    p.condExpect s f = 0 := by
  classical
  unfold FinProb.condExpect
  have hsum0 : (∑ a ∈ s, p.mass a) = 0 := by
    simpa [FinProb.prob] using h
  have hzero : ∀ a ∈ s, p.mass a = 0 := by
    intro a ha
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => p.nonneg x)).mp hsum0 a ha
  have hsum : (∑ a ∈ s, p.mass a * f a) = 0 :=
    Finset.sum_eq_zero fun a ha => by simp [hzero a ha]
  rw [hsum, h]
  simp

lemma condExpect_smul [DecidableEq α] (p : FinProb α) (s : Finset α)
    (c : ℝ) (f : α → ℝ) :
    p.condExpect s (fun a => c * f a) = c * p.condExpect s f := by
  classical
  unfold FinProb.condExpect
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma condExpect_add [DecidableEq α] (p : FinProb α) (s : Finset α)
    (f g : α → ℝ) :
    p.condExpect s (fun a => f a + g a) = p.condExpect s f + p.condExpect s g := by
  classical
  unfold FinProb.condExpect
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma condExpect_congr_on [DecidableEq α] (p : FinProb α) (s : Finset α)
    {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) :
    p.condExpect s f = p.condExpect s g := by
  classical
  unfold FinProb.condExpect
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h a ha]

lemma condExpect_map_preimage [DecidableEq α] [DecidableEq β]
    (p : FinProb α) (C : α → β) (Sβ : Finset β) (g : β → ℝ) :
    p.condExpect (Finset.univ.filter (fun a => C a ∈ Sβ)) (fun a => g (C a))
      = (p.map C).condExpect Sβ g := by
  classical
  let S : Finset α := Finset.univ.filter (fun a => C a ∈ Sβ)
  have hprob : (p.map C).prob Sβ = p.prob S := FinProb.prob_map p C Sβ
  by_cases hS : p.prob S = 0
  · have hqS : (p.map C).prob Sβ = 0 := by rw [hprob, hS]
    rw [FinProb.condExpect_eq_zero_of_prob_eq_zero p S _ hS,
      FinProb.condExpect_eq_zero_of_prob_eq_zero (p.map C) Sβ g hqS]
  · have hqS : 0 < (p.map C).prob Sβ := by
      rw [hprob]
      exact lt_of_le_of_ne (p.prob_nonneg S) (Ne.symm hS)
    have hSpos : 0 < p.prob S :=
      lt_of_le_of_ne (p.prob_nonneg S) (Ne.symm hS)
    rw [FinProb.condExpect_eq p S _ hSpos, FinProb.condExpect_eq (p.map C) Sβ g hqS, hprob]
    congr 1
    let g' : β → ℝ := fun b => if b ∈ Sβ then g b else 0
    have hmap := expect_map p C g'
    have hind : (fun a => if a ∈ S then g (C a) else 0) =
        (fun a => g' (C a)) := by
      funext a
      by_cases h : C a ∈ Sβ <;> simp [S, g', h]
    rw [hind]
    exact hmap.symm

/-- The product of a finite family of distributions. -/
noncomputable def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, FinProb (X i)) : FinProb (∀ i, X i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg (x i)
  sum_eq_one := by
    classical
    have h := Finset.prod_univ_sum
      (ι := ι) (t := fun i : ι => (Finset.univ : Finset (X i)))
      (f := fun i j => (p i).mass j)
    rw [Fintype.piFinset_univ] at h
    simpa [FinProb.sum_mass] using h.symm

@[simp] lemma pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, FinProb (X i)) (x : ∀ i, X i) :
    (pi p).mass x = ∏ i, (p i).mass (x i) := rfl

lemma pi_bind_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (p : ∀ i, FinProb (X i)) (K : ∀ i, X i → FinProb (Y i)) :
    (FinProb.pi p).bind (fun x => FinProb.pi (fun i => K i (x i)))
      = FinProb.pi (fun i => (p i).bind (K i)) := by
  classical
  rw [FinProb.mk.injEq]
  funext y
  rw [FinProb.bind_apply]
  change (∑ x : ∀ i, X i, (FinProb.pi p).mass x *
      (FinProb.pi (fun i => K i (x i))).mass y) =
    (FinProb.pi (fun i => (p i).bind (K i))).mass y
  simp only [FinProb.pi_apply, FinProb.bind_apply]
  have h := Fintype.prod_sum (R := ℝ)
    (f := fun i : ι => fun x : X i =>
      (p i).mass x * (K i x).mass (y i))
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

lemma map_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinProb α) (i0 : ι) (f : α → X i0) (c : ∀ i, X i) :
    p.map (fun a => Function.update c i0 (f a)) =
      FinProb.pi (fun i =>
        if h : i = i0 then h.symm ▸ (p.map f) else FinProb.pure (c i)) := by
  classical
  rw [FinProb.mk.injEq]
  funext y
  rw [FinProb.map_apply, FinProb.pi_apply]
  have hcond : ∀ a, Function.update c i0 (f a) = y ↔
      f a = y i0 ∧ ∀ i, i ≠ i0 → c i = y i := by
    intro a
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using congrFun h i0
      · intro i hi
        have h' := congrFun h i
        simpa [Function.update_of_ne hi] using h'
    · rintro ⟨h0, hrest⟩
      funext i
      by_cases hi : i = i0
      · subst hi
        simpa using h0
      · simp [Function.update_of_ne hi, hrest i hi]
  by_cases h : ∀ i, i ≠ i0 → c i = y i
  · have hprod : (∏ i, ((if hi : i = i0 then
        (hi.symm ▸ (p.map f)) else FinProb.pure (c i)).mass (y i))) =
        (p.map f).mass (y i0) := by
      rw [Finset.prod_eq_single i0]
      · simp
      · intro i _ hi
        have hci : c i = y i := h i hi
        simp [hi, FinProb.pure_apply, hci.symm]
      · intro hi
        exact (hi (Finset.mem_univ i0)).elim
    rw [hprod]
    rw [FinProb.map_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hfa : f a = y i0
    · have hconda : Function.update c i0 (f a) = y :=
        (hcond a).mpr ⟨hfa, h⟩
      rw [if_pos hconda, if_pos hfa]
    · have hconda : ¬ Function.update c i0 (f a) = y := by
        intro hc
        exact hfa ((hcond a).mp hc).1
      rw [if_neg hconda, if_neg hfa]
  · push_neg at h
    obtain ⟨i, hi, hci⟩ := h
    have hyci : y i ≠ c i := fun h' => hci h'.symm
    have hsum : (∑ a, if Function.update c i0 (f a) = y then p.mass a else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ Function.update c i0 (f a) = y := by
        intro hc
        exact hci (((hcond a).mp hc).2 i hi)
      simp [hne]
    rw [hsum]
    have hprod_zero : (∏ i, ((if hi : i = i0 then
        (hi.symm ▸ (p.map f)) else FinProb.pure (c i)).mass (y i))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, FinProb.pure_apply, hyci]
    rw [hprod_zero]

end FinProb

end LeafCondition
