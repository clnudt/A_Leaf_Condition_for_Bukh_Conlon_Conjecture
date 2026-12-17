import LeafCondition.Host
import Mathlib

/-!
# Near-regular hosts

Definitions and elementary consequences of κ-near-regularity used in Section 2
of the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace BipartiteHost

variable (h : BipartiteHost V)

/-- The order `n = v(G)`. -/
noncomputable def n (h : BipartiteHost V) : ℕ := Fintype.card V

/-- The average degree `d = 2e(G)/n`. -/
noncomputable def avgDegree (h : BipartiteHost V) : ℝ :=
  (2 * (ecard h.G : ℝ)) / (h.n : ℝ)

/-- `p = d/n`. -/
noncomputable def p (h : BipartiteHost V) : ℝ := h.avgDegree / (h.n : ℝ)

/-- The paper's `κ-near-regular` condition: `Δ(G) ≤ κ δ(G)` and `δ(G) > 0`. -/
def IsNearRegular (h : BipartiteHost V) (κ : ℝ) : Prop :=
  0 < κ ∧ ∃ δ : ℝ, 0 < δ ∧
    (∀ v : V, δ ≤ (deg h.G v : ℝ)) ∧
    (∀ v : V, (deg h.G v : ℝ) ≤ κ * δ)

/-- Degree bounds `d/κ ≤ d_G(v) ≤ κ d`. -/
def HasDegreeBounds (h : BipartiteHost V) (κ : ℝ) : Prop :=
  ∀ v : V, h.avgDegree / κ ≤ (deg h.G v : ℝ) ∧
    (deg h.G v : ℝ) ≤ κ * h.avgDegree

lemma n_eq_card : h.n = Fintype.card V := rfl

lemma avgDegree_eq_sum_deg_div :
    h.avgDegree = (∑ v : V, (deg h.G v : ℝ)) / (h.n : ℝ) := by
  unfold avgDegree
  have hsum : (∑ v : V, (deg h.G v : ℝ)) = 2 * (ecard h.G : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_deg_eq_two_mul_ecard h.G
  congr 1
  exact hsum.symm

lemma nearRegular_degreeBounds {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) :
    h.HasDegreeBounds κ := by
  rcases hNr with ⟨hκpos, δ, hδpos, hδle, hle⟩
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ v : V, (deg h.G v : ℝ)) = 2 * (ecard h.G : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_deg_eq_two_mul_ecard h.G
  have hsumlo : (h.n : ℝ) * δ ≤ ∑ v : V, (deg h.G v : ℝ) := by
    calc
      (h.n : ℝ) * δ = ∑ v : V, δ := by simp [n]
      _ ≤ ∑ v : V, (deg h.G v : ℝ) :=
        Finset.sum_le_sum fun v _ => hδle v
  have hsumhi : (∑ v : V, (deg h.G v : ℝ)) ≤ (h.n : ℝ) * (κ * δ) := by
    calc
      (∑ v : V, (deg h.G v : ℝ)) ≤ ∑ v : V, κ * δ :=
        Finset.sum_le_sum fun v _ => hle v
      _ = (h.n : ℝ) * (κ * δ) := by simp [n]
  have havglo : δ ≤ h.avgDegree := by
    rw [h.avgDegree_eq_sum_deg_div]
    rw [le_div_iff₀ hnR]
    nlinarith [hsumlo]
  have havghi : h.avgDegree ≤ κ * δ := by
    rw [h.avgDegree_eq_sum_deg_div]
    rw [div_le_iff₀ hnR]
    nlinarith [hsumhi]
  intro v
  refine ⟨?_, ?_⟩
  · have hδ : h.avgDegree / κ ≤ δ := by
      rw [div_le_iff₀ hκpos]
      nlinarith [havghi]
    exact hδ.trans (hδle v)
  · calc
      (deg h.G v : ℝ) ≤ κ * δ := hle v
      _ ≤ κ * h.avgDegree :=
        mul_le_mul_of_nonneg_left havglo (le_of_lt hκpos)

end BipartiteHost

end LeafCondition
