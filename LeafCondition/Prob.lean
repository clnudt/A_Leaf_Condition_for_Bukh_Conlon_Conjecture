import Mathlib

/-!
# Finite probability spaces

The paper works exclusively with finite random experiments.  We use a light
real-valued finite distribution; events are `Finset`s, so all probability
identities are finite sums.
-/

open scoped BigOperators

namespace LeafCondition

/-- A probability distribution on a finite type. -/
structure FinProb (α : Type*) [Fintype α] where
  /-- the point masses -/
  mass : α → ℝ
  /-- masses are nonnegative -/
  nonneg : ∀ a, 0 ≤ mass a
  /-- the total mass is one -/
  sum_eq_one : ∑ a, mass a = 1

namespace FinProb

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[simp] lemma mass_nonneg (p : FinProb α) (a : α) : 0 ≤ p.mass a := p.nonneg a

@[simp] lemma sum_mass (p : FinProb α) : ∑ a, p.mass a = 1 := p.sum_eq_one

/-! ### Events -/

/-- Probability of a finite event. -/
noncomputable def prob (p : FinProb α) (s : Finset α) : ℝ :=
  ∑ a ∈ s, p.mass a

lemma prob_nonneg (p : FinProb α) (s : Finset α) : 0 ≤ p.prob s :=
  Finset.sum_nonneg fun a _ => p.nonneg a

lemma prob_le_one (p : FinProb α) (s : Finset α) : p.prob s ≤ 1 := by
  unfold prob
  calc
    (∑ a ∈ s, p.mass a) ≤ ∑ a, p.mass a := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_
      intro x _ _
      exact p.nonneg x
    _ = 1 := p.sum_mass

@[simp] lemma prob_univ (p : FinProb α) : p.prob Finset.univ = 1 := by
  simp [prob, p.sum_mass]

@[simp] lemma prob_empty (p : FinProb α) : p.prob ∅ = 0 := by
  simp [prob]

@[simp] lemma prob_univ_sdiff [DecidableEq α] (p : FinProb α) (s : Finset α) :
    p.prob (Finset.univ \ s) = 1 - p.prob s := by
  unfold prob
  rw [← p.sum_mass, ← Finset.sum_sdiff (Finset.subset_univ s)]
  ring

lemma prob_mono (p : FinProb α) {s t : Finset α} (h : s ⊆ t) : p.prob s ≤ p.prob t := by
  unfold prob
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => p.nonneg x)

lemma prob_union_of_disjoint [DecidableEq α] (p : FinProb α) {s t : Finset α} (h : Disjoint s t) :
    p.prob (s ∪ t) = p.prob s + p.prob t := by
  unfold prob
  rw [Finset.sum_union h]

lemma prob_inter_add_prob_sdiff [DecidableEq α] (p : FinProb α) (s t : Finset α) :
    p.prob (s ∩ t) + p.prob (s \ t) = p.prob s := by
  have hdisj : Disjoint (s ∩ t) (s \ t) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp hx).2
  rw [← prob_union_of_disjoint p hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

lemma prob_congr (p : FinProb α) {s t : Finset α} (h : s = t) : p.prob s = p.prob t := by
  rw [h]

/-! ### Expectation -/

/-- Expectation of a real-valued function. -/
noncomputable def expect (p : FinProb α) (f : α → ℝ) : ℝ :=
  ∑ a, p.mass a * f a

lemma expect_nonneg (p : FinProb α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ p.expect f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (hf a)

@[simp] lemma expect_const (p : FinProb α) (c : ℝ) : p.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, p.sum_mass, one_mul]

lemma expect_add (p : FinProb α) (f g : α → ℝ) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma expect_smul (p : FinProb α) (c : ℝ) (f : α → ℝ) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma expect_mono (p : FinProb α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g := by
  unfold expect
  refine Finset.sum_le_sum fun a _ => ?_
  exact mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

lemma expect_indicator (p : FinProb α) [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    p.expect (fun a => if a ∈ s then f a else 0) = ∑ a ∈ s, p.mass a * f a := by
  unfold expect
  have h : ∀ a, p.mass a * (if a ∈ s then f a else 0) =
      if a ∈ s then p.mass a * f a else 0 := by
    intro a
    by_cases ha : a ∈ s <;> simp [ha]
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  rw [Finset.sum_ite_mem]
  simp

/-! ### Operations on distributions -/

/-- A point mass. -/
noncomputable def pure [DecidableEq α] (a : α) : FinProb α where
  mass b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  sum_eq_one := by simp

@[simp] lemma pure_apply [DecidableEq α] (a b : α) :
    (pure a).mass b = if b = a then 1 else 0 := rfl

/-- Pushforward of a distribution along a function. -/
noncomputable def map [DecidableEq β] (f : α → β) (p : FinProb α) : FinProb β where
  mass b := ∑ a, if f a = b then p.mass a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by split_ifs <;> [exact p.nonneg a; exact le_rfl]
  sum_eq_one := by
    calc
      (∑ b, ∑ a, if f a = b then p.mass a else 0)
          = ∑ a, ∑ b, if f a = b then p.mass a else 0 := Finset.sum_comm
      _ = ∑ a, p.mass a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp
      _ = 1 := p.sum_mass

@[simp] lemma map_apply [DecidableEq β] (f : α → β) (p : FinProb α) (b : β) :
    (p.map f).mass b = ∑ a, if f a = b then p.mass a else 0 := rfl

/-- Composition of a distribution with a Markov kernel. -/
noncomputable def bind (p : FinProb α) (K : α → FinProb β) : FinProb β where
  mass b := ∑ a, p.mass a * (K a).mass b
  nonneg b := Finset.sum_nonneg fun a _ =>
    mul_nonneg (p.nonneg a) ((K a).nonneg b)
  sum_eq_one := by
    calc
      (∑ b, ∑ a, p.mass a * (K a).mass b)
          = ∑ a, ∑ b, p.mass a * (K a).mass b := Finset.sum_comm
      _ = ∑ a, p.mass a * (∑ b, (K a).mass b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
      _ = 1 := by simp [p.sum_mass]

@[simp] lemma bind_apply (p : FinProb α) (K : α → FinProb β) (b : β) :
    (p.bind K).mass b = ∑ a, p.mass a * (K a).mass b := rfl

/-! ### Conditioning -/

/-- Conditioning on an event of positive probability. -/
noncomputable def cond [DecidableEq α] (p : FinProb α) (s : Finset α)
    (hs : 0 < p.prob s) : FinProb α where
  mass a := if a ∈ s then p.mass a / p.prob s else 0
  nonneg a := by
    split_ifs with ha
    · exact div_nonneg (p.nonneg a) (le_of_lt hs)
    · exact le_rfl
  sum_eq_one := by
    calc
      (∑ a, if a ∈ s then p.mass a / p.prob s else 0)
          = (∑ a, if a ∈ s then p.mass a else 0) / p.prob s := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a ∈ s <;> simp [ha]
      _ = 1 := by
            have h : (∑ a, if a ∈ s then p.mass a else 0) = p.prob s := by
              unfold prob
              rw [Finset.sum_ite_mem]
              simp
            rw [h]
            exact div_self (ne_of_gt hs)

@[simp] lemma cond_apply [DecidableEq α] (p : FinProb α) (s : Finset α)
    (hs : 0 < p.prob s) (a : α) :
    (p.cond s hs).mass a = if a ∈ s then p.mass a / p.prob s else 0 := rfl

/-- Conditional expectation of `f` given the event `s`. -/
noncomputable def condExpect [DecidableEq α] (p : FinProb α) (s : Finset α)
    (f : α → ℝ) : ℝ :=
  (∑ a ∈ s, p.mass a * f a) / p.prob s

lemma condExpect_eq [DecidableEq α] (p : FinProb α) (s : Finset α) (f : α → ℝ)
    (hs : 0 < p.prob s) :
    p.condExpect s f = (p.expect (fun a => if a ∈ s then f a else 0)) / p.prob s := by
  unfold condExpect
  rw [expect_indicator]

/-- Conditional expectation of `h` given `Y = b`, as a function of `b`. -/
noncomputable def condExpectOn [DecidableEq α] [DecidableEq β]
    (p : FinProb α) (Y : α → β) (h : α → ℝ) (b : β) : ℝ :=
  p.condExpect (Finset.univ.filter (fun a => Y a = b)) h

end FinProb

end LeafCondition
