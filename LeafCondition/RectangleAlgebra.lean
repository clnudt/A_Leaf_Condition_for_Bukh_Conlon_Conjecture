import Mathlib

/-! # Sum form of the rectangle identity

If a real-valued function on a product of finite types satisfies the pointwise
rank-one identity
\[
  f(a,b)\,f(a',b')=f(a,b')\,f(a',b),
\]
then its sums over rectangles factor.  This is the algebraic step converting
the phase-law rectangle identity into event-level conditional independence.
-/

namespace LeafCondition

lemma rectangle_sum_identity {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : A → B → ℝ)
    (h : ∀ a a' b b', f a b * f a' b' = f a b' * f a' b)
    (SA : Finset A) (SB : Finset B) :
    (∑ a ∈ SA, ∑ b ∈ SB, f a b) * (∑ a, ∑ b, f a b) =
      (∑ a ∈ SA, ∑ b, f a b) * (∑ a, ∑ b ∈ SB, f a b) := by
  classical
  by_cases hzero : ∀ a b, f a b = 0
  · simp [hzero]
  · have hex : ∃ a b, f a b ≠ 0 := by
      by_contra hnot
      apply hzero
      intro a b
      by_contra hne
      exact hnot ⟨a, b, hne⟩
    obtain ⟨a0, b0, hne⟩ := hex
    let u : A → ℝ := fun a => f a b0
    let v : B → ℝ := fun b => f a0 b
    let c : ℝ := f a0 b0
    have hc : c ≠ 0 := hne
    have hfac : ∀ a b, f a b = u a * v b / c := by
      intro a b
      have hh := h a a0 b b0
      field_simp [hc]
      simpa [u, v, c, mul_comm, mul_left_comm, mul_assoc] using hh
    have hinner : ∀ (a : A) (Y : Finset B),
        (∑ b ∈ Y, u a * v b / c) = u a * (∑ b ∈ Y, v b) / c := by
      intro a Y
      rw [← Finset.sum_div, ← Finset.mul_sum]
    have hsum : ∀ (X : Finset A) (Y : Finset B),
        (∑ a ∈ X, ∑ b ∈ Y, f a b) =
          (∑ a ∈ X, u a) * (∑ b ∈ Y, v b) / c := by
      intro X Y
      simp_rw [hfac]
      calc
        (∑ a ∈ X, ∑ b ∈ Y, u a * v b / c)
            = ∑ a ∈ X, (u a * (∑ b ∈ Y, v b) / c) := by
                apply Finset.sum_congr rfl
                intro a _
                exact hinner a Y
        _ = (∑ a ∈ X, u a * (∑ b ∈ Y, v b)) / c := by
                rw [Finset.sum_div]
        _ = (∑ a ∈ X, u a) * (∑ b ∈ Y, v b) / c := by
                rw [Finset.sum_mul]
    rw [hsum SA SB, hsum Finset.univ Finset.univ, hsum SA Finset.univ,
      hsum Finset.univ SB]
    field_simp [hc]

lemma rectangle_sum_identity_subset {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : A → B → ℝ)
    (h : ∀ a a' b b', f a b * f a' b' = f a b' * f a' b)
    (SA A0 : Finset A) (SB B0 : Finset B) :
    (∑ a ∈ SA, ∑ b ∈ SB, f a b) * (∑ a ∈ A0, ∑ b ∈ B0, f a b) =
      (∑ a ∈ SA, ∑ b ∈ B0, f a b) * (∑ a ∈ A0, ∑ b ∈ SB, f a b) := by
  classical
  by_cases hzero : ∀ a b, f a b = 0
  · simp [hzero]
  · have hex : ∃ a b, f a b ≠ 0 := by
      by_contra hnot
      apply hzero
      intro a b
      by_contra hne
      exact hnot ⟨a, b, hne⟩
    obtain ⟨a0, b0, hne⟩ := hex
    let u : A → ℝ := fun a => f a b0
    let v : B → ℝ := fun b => f a0 b
    let c : ℝ := f a0 b0
    have hc : c ≠ 0 := hne
    have hfac : ∀ a b, f a b = u a * v b / c := by
      intro a b
      have hh := h a a0 b b0
      field_simp [hc]
      simpa [u, v, c, mul_comm, mul_left_comm, mul_assoc] using hh
    have hinner : ∀ (a : A) (Y : Finset B),
        (∑ b ∈ Y, u a * v b / c) = u a * (∑ b ∈ Y, v b) / c := by
      intro a Y
      rw [← Finset.sum_div, ← Finset.mul_sum]
    have hsum : ∀ (X : Finset A) (Y : Finset B),
        (∑ a ∈ X, ∑ b ∈ Y, f a b) =
          (∑ a ∈ X, u a) * (∑ b ∈ Y, v b) / c := by
      intro X Y
      simp_rw [hfac]
      calc
        (∑ a ∈ X, ∑ b ∈ Y, u a * v b / c)
            = ∑ a ∈ X, (u a * (∑ b ∈ Y, v b) / c) := by
                apply Finset.sum_congr rfl
                intro a _
                exact hinner a Y
        _ = (∑ a ∈ X, u a * (∑ b ∈ Y, v b)) / c := by
                rw [Finset.sum_div]
        _ = (∑ a ∈ X, u a) * (∑ b ∈ Y, v b) / c := by
                rw [Finset.sum_mul]
    rw [hsum SA SB, hsum A0 B0, hsum SA B0, hsum A0 SB]
    field_simp [hc]

end LeafCondition
