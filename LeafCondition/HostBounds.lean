import LeafCondition.Regular
import Mathlib

/-!
# Elementary bounds for near-regular bipartite hosts

These are the consequences of near-regularity used in Section 2 of the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace BipartiteHost

variable (h : BipartiteHost V)

/-- The size of one colour class. -/
noncomputable def classSize (b : Bool) : ℕ :=
  (Finset.univ.filter (fun v : V => h.colour v = b)).card

lemma classSize_le_n (b : Bool) : (h.classSize b : ℝ) ≤ (h.n : ℝ) := by
  unfold classSize n
  have hle := Finset.card_le_card
    (Finset.filter_subset (fun v : V => h.colour v = b) (Finset.univ : Finset V))
  exact_mod_cast hle

lemma deg_le_card (v : V) : deg h.G v ≤ Fintype.card V := by
  unfold deg
  exact Finset.card_le_card (Finset.subset_univ _)

lemma avgDegree_le_n (hn : 0 < h.n) : h.avgDegree ≤ (h.n : ℝ) := by
  classical
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  have hsum : (∑ v : V, (deg h.G v : ℝ)) = 2 * (ecard h.G : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_deg_eq_two_mul_ecard h.G
  have hle : (∑ v : V, (deg h.G v : ℝ)) ≤ (h.n : ℝ) * (h.n : ℝ) := by
    calc
      (∑ v : V, (deg h.G v : ℝ)) ≤ ∑ _v : V, (Fintype.card V : ℝ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        exact_mod_cast h.deg_le_card v
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by simp
      _ = (h.n : ℝ) * (h.n : ℝ) := by rfl
  rw [h.avgDegree_eq_sum_deg_div, div_le_iff₀ hnR]
  simpa using hle

lemma p_le_one (hn : 0 < h.n) : h.p ≤ 1 := by
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  unfold p
  rw [div_le_one hnR]
  exact h.avgDegree_le_n hn

lemma avgDegree_pos (hn : 0 < h.n) (hE : 0 < ecard h.G) : 0 < h.avgDegree := by
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  unfold avgDegree
  have he : (0 : ℝ) < (ecard h.G : ℝ) := by exact_mod_cast hE
  positivity

lemma deg_pos_of_nearRegular {κ : ℝ} (hNr : h.IsNearRegular κ) :
    ∀ v : V, 0 < deg h.G v := by
  rcases hNr with ⟨hκpos, δ, hδpos, hδle, hle⟩
  intro v
  have h : (0 : ℝ) < (deg h.G v : ℝ) := lt_of_lt_of_le hδpos (hδle v)
  exact_mod_cast h

lemma edge_pos_of_nearRegular {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) :
    0 < ecard h.G := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by simpa [n] using hn)
  have hsumpos : 0 < ∑ v : V, deg h.G v := by
    exact Finset.sum_pos (fun v _ => h.deg_pos_of_nearRegular hNr v) Finset.univ_nonempty
  have hsum := sum_deg_eq_two_mul_ecard h.G
  omega

lemma p_pos {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) (hE : 0 < ecard h.G) :
    0 < h.p := by
  unfold p
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  exact div_pos (h.avgDegree_pos hn hE) hnR

lemma classSize_ge {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) (hE : 0 < ecard h.G)
    (b : Bool) :
    (h.n : ℝ) / (2 * κ) ≤ (h.classSize b : ℝ) := by
  classical
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 < h.avgDegree := h.avgDegree_pos hn hE
  have hbounds := h.nearRegular_degreeBounds hNr hn
  rcases hNr with ⟨hκpos, δ, hδpos, hδle, hle⟩
  have hsum_class :
      (∑ v ∈ Finset.univ.filter (fun v : V => h.colour v = b), (deg h.G v : ℝ)) =
        (ecard h.G : ℝ) := by
    exact_mod_cast (h.sum_deg_class b)
  have hleclass : (ecard h.G : ℝ) ≤
      (h.classSize b : ℝ) * (κ * h.avgDegree) := by
    rw [← hsum_class]
    calc
      (∑ v ∈ Finset.univ.filter (fun v : V => h.colour v = b), (deg h.G v : ℝ))
          ≤ ∑ _v ∈ Finset.univ.filter (fun v : V => h.colour v = b), (κ * h.avgDegree) := by
            refine Finset.sum_le_sum fun v _ => ?_
            exact (hbounds v).2
      _ = (h.classSize b : ℝ) * (κ * h.avgDegree) := by
        simp [classSize, Finset.sum_const, nsmul_eq_mul]
  have hnd : (2 : ℝ) * (ecard h.G : ℝ) = (h.n : ℝ) * h.avgDegree := by
    unfold avgDegree
    field_simp [ne_of_gt hnR]
  have hineq : (h.n : ℝ) * h.avgDegree ≤
      2 * (h.classSize b : ℝ) * (κ * h.avgDegree) := by
    nlinarith [hnd, hleclass]
  have hκpos' : 0 < κ := hκpos
  have hdpos' : 0 < h.avgDegree := hdpos
  have hineq' : (h.n : ℝ) ≤ 2 * (h.classSize b : ℝ) * κ := by
    have h2 : (h.n : ℝ) * h.avgDegree ≤ (2 * (h.classSize b : ℝ) * κ) * h.avgDegree := by
      nlinarith [hineq]
    exact le_of_mul_le_mul_right h2 hdpos'
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * κ)]
  nlinarith [hineq']

end BipartiteHost

end LeafCondition
