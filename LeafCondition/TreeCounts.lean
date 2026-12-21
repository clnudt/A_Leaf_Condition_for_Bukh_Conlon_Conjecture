import LeafCondition.Basic
import Mathlib

/-!
# Elementary counts for leaf-rooted trees

Consequences of Lemma 2.2 and the leaf-rooted hypothesis that are used in the
reduction of Theorem 1.3.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma card_R_add_m : rt.R.card + rt.m = Fintype.card V := by
  classical
  have h := Finset.card_union_of_disjoint rt.R_disjoint_I
  rw [rt.univ_eq_union] at h
  simp only [Finset.card_univ] at h
  rw [m, ← h]

lemma eT_succ_card : rt.eT + 1 = Fintype.card V := by
  classical
  rw [eT, ecard]
  exact SimpleGraph.IsTree.card_edgeFinset rt.isTree

lemma eT_eq : rt.eT = rt.m + rt.R.card - 1 := by
  have h1 := rt.eT_succ_card
  have h2 := rt.card_R_add_m
  omega

/-- Sum of root degrees over the non-root vertices equals the number of roots. -/
lemma sum_dR_eq_R_card : (∑ v ∈ rt.I, rt.dR v) = rt.R.card := by
  classical
  have hcomm : (∑ v ∈ rt.I, (nbrsIn rt.G v rt.R).card) =
      ∑ r ∈ rt.R, (nbrsIn rt.G r rt.I).card := by
    simpa using sum_nbrsIn_comm rt.G rt.I rt.R
  have hdeg : ∀ r ∈ rt.R, (nbrsIn rt.G r rt.I).card = 1 := by
    intro r hr
    have heq : nbrsIn rt.G r rt.I = nbrs rt.G r := by
      ext u
      rw [mem_nbrsIn, mem_nbrs]
      constructor
      · rintro ⟨h, _⟩; exact h
      · intro hru
        refine ⟨hru, ?_⟩
        rw [mem_I]
        intro huR
        exact rt.R_independent hr huR hru
    rw [heq]
    simpa [deg] using (rt.roots_iff_deg_one r).mp hr
  calc
    (∑ v ∈ rt.I, rt.dR v) = ∑ v ∈ rt.I, (nbrsIn rt.G v rt.R).card := rfl
    _ = ∑ r ∈ rt.R, (nbrsIn rt.G r rt.I).card := hcomm
    _ = ∑ r ∈ rt.R, 1 := Finset.sum_congr rfl hdeg
    _ = rt.R.card := by simp

lemma two_mul_m_le_R_card (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) :
    2 * rt.m ≤ rt.R.card := by
  calc
    2 * rt.m = ∑ v ∈ rt.I, 2 := by
      simp [m, Finset.sum_const, Nat.mul_comm]
    _ ≤ ∑ v ∈ rt.I, rt.dR v := by
      refine Finset.sum_le_sum fun v hv => hdeg v hv
    _ = rt.R.card := rt.sum_dR_eq_R_card

lemma two_mul_m_le_eT (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) :
    2 * rt.m ≤ rt.eT := by
  have hR := rt.two_mul_m_le_R_card hdeg
  have he := rt.eT_eq
  have hm := rt.m_pos
  omega

lemma one_lt_rho (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) : 1 < rt.rho := by
  classical
  have hmpos : (0 : ℝ) < (rt.m : ℝ) := by exact_mod_cast rt.m_pos
  have h2 : (2 * (rt.m : ℝ)) ≤ (rt.eT : ℝ) := by
    exact_mod_cast rt.two_mul_m_le_eT hdeg
  rw [rho, lt_div_iff₀ hmpos]
  nlinarith

end LeafRootedTree

end LeafCondition
