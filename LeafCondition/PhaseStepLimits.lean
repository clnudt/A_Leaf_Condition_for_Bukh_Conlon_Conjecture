import LeafCondition.Counterexample
import LeafCondition.OneBoundarySequence

/-! # Asymptotic limits for the phase-step collision terms

Small real-analysis lemmas used to show that the collision error terms in the
extended acceptance bound tend to zero along a counterexample sequence.
-/

namespace LeafCondition

open Filter
open scoped Topology

universe u

lemma tendsto_delta_div {δ : ℕ → ℝ} {τ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => δ n / τ) atTop (𝓝 0) := by
  simpa using hδ.div_const τ

lemma eventually_ratio_lt {d : ℕ → ℝ} (hd : ∀ n : ℕ, (n : ℝ) + 1 ≤ d n)
    {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C / d n < ε := by
  by_cases hC : 0 ≤ C
  · let N : ℕ := Nat.ceil (C / ε)
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro n hn
    have hN : C / ε ≤ (N : ℝ) := Nat.le_ceil (C / ε)
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd1 : (n : ℝ) + 1 ≤ d n := hd n
    have hdpos : 0 < d n := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hgt : C / ε < d n := by linarith
    have hCε : C < ε * d n := by
      have := (div_lt_iff₀ hε).mp hgt
      nlinarith
    exact (div_lt_iff₀ hdpos).mpr hCε
  · have hCneg : C < 0 := lt_of_not_ge hC
    refine Filter.Eventually.of_forall ?_
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdpos : 0 < d n := by
      have := hd n
      linarith
    exact lt_of_lt_of_le (div_neg_of_neg_of_pos hCneg hdpos) (le_of_lt hε)

lemma eventually_collision_bracket_lt {δ d : ℕ → ℝ} {τ κ : ℝ}
    (hτ : 0 < τ) (hκ : 0 < κ) (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n : ℕ, (n : ℝ) + 1 ≤ d n)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop,
      A * (δ n / τ) + B * (κ / d n) + C * (δ n / τ) < L := by
  have h1 : ∀ᶠ n : ℕ in atTop, (A + C) * (δ n / τ) < L / 2 :=
    eventually_mul_delta_lt (C := A + C) (τ := L / 2) (by linarith)
      (tendsto_delta_div hδ)
  have h2 : ∀ᶠ n : ℕ in atTop, B * (κ / d n) < L / 2 := by
    have hC0 : 0 ≤ B * κ := mul_nonneg hB (le_of_lt hκ)
    have hlim := eventually_ratio_lt (d := d) hd (C := B * κ) (ε := L / 2) (by linarith)
    filter_upwards [hlim] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdpos : 0 < d n := by
      have := hd n
      linarith
    have heq : B * (κ / d n) = B * κ / d n := by
      rw [mul_div_assoc]
    rw [heq]
    exact hn
  filter_upwards [h1, h2] with n hn1 hn2
  have heq : A * (δ n / τ) + B * (κ / d n) + C * (δ n / τ) =
      (A + C) * (δ n / τ) + B * (κ / d n) := by ring
  rw [heq]
  linarith

end LeafCondition
