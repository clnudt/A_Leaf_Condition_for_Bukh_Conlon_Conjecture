import LeafCondition.HostBounds
import Mathlib

/-!
# The degree marginal `\nu`

The root-image marginal of a random tree homomorphism is the degree-weighted
distribution `ν(v) = d(v)/e`. Under near-regularity its atoms are bounded below.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace BipartiteHost

variable (h : BipartiteHost V)

noncomputable def nu (v : V) : ℝ :=
  (deg h.G v : ℝ) / (ecard h.G : ℝ)

lemma nu_pos {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) (v : V) :
    0 < h.nu v := by
  classical
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  have hκpos : 0 < κ := hNr.1
  have hE := h.edge_pos_of_nearRegular hNr hn
  have hEpos : (0 : ℝ) < (ecard h.G : ℝ) := by exact_mod_cast hE
  have hdpos : 0 < h.avgDegree := h.avgDegree_pos hn hE
  have hbounds := h.nearRegular_degreeBounds hNr hn
  have hdeg : h.avgDegree / κ ≤ (deg h.G v : ℝ) := (hbounds v).1
  have hdegpos : 0 < (deg h.G v : ℝ) :=
    lt_of_lt_of_le (div_pos hdpos hκpos) hdeg
  unfold nu
  exact div_pos hdegpos hEpos

lemma nu_ge {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) (v : V) :
    2 / (κ * (h.n : ℝ)) ≤ h.nu v := by
  classical
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  have hκpos : 0 < κ := hNr.1
  have hE := h.edge_pos_of_nearRegular hNr hn
  have hEpos : (0 : ℝ) < (ecard h.G : ℝ) := by exact_mod_cast hE
  have hdpos : 0 < h.avgDegree := h.avgDegree_pos hn hE
  have hbounds := h.nearRegular_degreeBounds hNr hn
  have hdeg : h.avgDegree / κ ≤ (deg h.G v : ℝ) := (hbounds v).1
  have havg : h.avgDegree = 2 * (ecard h.G : ℝ) / (h.n : ℝ) := rfl
  rw [havg] at hdeg
  have hdeg' : 2 * (ecard h.G : ℝ) / (κ * (h.n : ℝ)) ≤
      (deg h.G v : ℝ) := by
    field_simp [hnR.ne', hκpos.ne'] at hdeg ⊢
    linarith
  unfold nu
  field_simp [hκpos.ne', hnR.ne', hEpos.ne']
  have h := hdeg'
  field_simp [hκpos.ne', hnR.ne'] at h
  ring_nf at h ⊢
  linarith

lemma nu_le {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n) (v : V) :
    h.nu v ≤ 2 * κ / (h.n : ℝ) := by
  classical
  have hnR : (0 : ℝ) < (h.n : ℝ) := by exact_mod_cast hn
  have hκpos : 0 < κ := hNr.1
  have hE := h.edge_pos_of_nearRegular hNr hn
  have hEpos : (0 : ℝ) < (ecard h.G : ℝ) := by exact_mod_cast hE
  have hbounds := h.nearRegular_degreeBounds hNr hn
  have hdeg : (deg h.G v : ℝ) ≤ κ * h.avgDegree := (hbounds v).2
  have havg : h.avgDegree = 2 * (ecard h.G : ℝ) / (h.n : ℝ) := rfl
  rw [havg] at hdeg
  change (deg h.G v : ℝ) / (ecard h.G : ℝ) ≤ 2 * κ / (h.n : ℝ)
  rw [div_le_div_iff₀ hEpos hnR]
  have hmul := mul_le_mul_of_nonneg_right hdeg (le_of_lt hnR)
  have hright : (κ * (2 * (ecard h.G : ℝ) / (h.n : ℝ))) * (h.n : ℝ) =
      2 * κ * (ecard h.G : ℝ) := by
    field_simp [hnR.ne']
  rw [hright] at hmul
  exact hmul

end BipartiteHost

end LeafCondition
