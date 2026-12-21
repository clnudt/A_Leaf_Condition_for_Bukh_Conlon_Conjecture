import Mathlib

/-!
# Algebra for the likelihood bound

The real-number inequality behind Lemma 3.6(ii).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

lemma likelihood_bound
    (Q0 θ θ' σ ν d n p τ κ ε : ℝ)
    (hθ0 : 0 ≤ θ) (hθ'pos : 0 < θ') (hθle : θ ≤ θ')
    (hσpos : 0 < σ) (hσ : ε / n ≤ σ)
    (hνpos : 0 < ν) (hν : 2 / (κ * n) ≤ ν)
    (hQ0 : 0 ≤ Q0) (hτ : 0 < τ) (hd : 0 < d) (hn : 0 < n)
    (hp : p = d / n) (hp_pos : 0 < p) (hκ : 0 < κ) (hε : 0 < ε) :
    (θ / ν) * (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2 * σ * θ')) ≤
      (κ ^ 3 / (2 * τ ^ 2 * ε)) * (p⁻¹) ^ 2 * Q0 := by
  classical
  have hεn_pos : 0 < ε / n := div_pos hε hn
  have hνlb_pos : 0 < 2 / (κ * n) := div_pos (by norm_num) (mul_pos hκ hn)
  have hmul : (ε / n) * (2 / (κ * n)) ≤ σ * ν :=
    mul_le_mul hσ hν (le_of_lt hνlb_pos) (le_of_lt hσpos)
  have hleft : (ε / n) * (2 / (κ * n)) = 2 * ε / (κ * n ^ 2) := by
    field_simp [ne_of_gt hn, ne_of_gt hκ]
  rw [hleft] at hmul
  have hprodpos : 0 < 2 * ε / (κ * n ^ 2) := by positivity
  have hinv : 1 / (σ * ν) ≤ κ * n ^ 2 / (2 * ε) := by
    have h := one_div_le_one_div_of_le hprodpos hmul
    have hright : 1 / (2 * ε / (κ * n ^ 2)) = κ * n ^ 2 / (2 * ε) := by
      field_simp [ne_of_gt hε, ne_of_gt hκ, ne_of_gt hn]
    rwa [hright] at h
  let C : ℝ := κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2 * σ)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    refine div_nonneg ?_ ?_
    · positivity
    · positivity
  have hCν_nonneg : 0 ≤ C / ν := div_nonneg hC_nonneg (le_of_lt hνpos)
  have hratio : θ / θ' ≤ 1 := by
    rw [div_le_one hθ'pos]
    exact hθle
  have hstep1 : (θ / ν) * (C / θ') ≤ C / ν := by
    calc
      (θ / ν) * (C / θ') = (C / ν) * (θ / θ') := by
        field_simp [ne_of_gt hνpos, ne_of_gt hθ'pos]
      _ ≤ (C / ν) * 1 := mul_le_mul_of_nonneg_left hratio hCν_nonneg
      _ = C / ν := by ring
  have hbase_nonneg : 0 ≤ κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2) := by
    refine div_nonneg ?_ ?_
    · positivity
    · positivity
  have hstep2 : C / ν ≤ (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2)) *
      (κ * n ^ 2 / (2 * ε)) := by
    have hCeq : C / ν = (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2)) * (1 / (σ * ν)) := by
      dsimp [C]
      field_simp [ne_of_gt hτ, ne_of_gt hd, ne_of_gt hσpos, ne_of_gt hνpos]
    rw [hCeq]
    exact mul_le_mul_of_nonneg_left hinv hbase_nonneg
  have hmain : (θ / ν) * (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2 * σ * θ')) ≤
      (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2)) * (κ * n ^ 2 / (2 * ε)) := by
    have hleft_eq : (θ / ν) * (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2 * σ * θ')) =
        (θ / ν) * (C / θ') := by
      dsimp [C]
      field_simp [ne_of_gt hτ, ne_of_gt hd, ne_of_gt hσpos, ne_of_gt hθ'pos]
    rw [hleft_eq]
    exact le_trans hstep1 hstep2
  have hfinal_eq : (κ ^ 2 * Q0 / (τ ^ 2 * d ^ 2)) * (κ * n ^ 2 / (2 * ε)) =
      (κ ^ 3 / (2 * τ ^ 2 * ε)) * (p⁻¹) ^ 2 * Q0 := by
    rw [hp]
    field_simp [ne_of_gt hd, ne_of_gt hn, ne_of_gt hε, ne_of_gt hτ]
  exact le_trans hmain (le_of_eq hfinal_eq)

end LeafCondition
