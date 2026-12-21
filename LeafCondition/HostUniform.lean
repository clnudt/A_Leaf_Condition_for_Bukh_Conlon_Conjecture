import LeafCondition.TreeMarginal
import LeafCondition.HostNu
import LeafCondition.HostStep

/-! # The uniform law on a host colour class

The reference measure in the component-recovery proof samples ordinary roots
uniformly from their prescribed colour class.  We define this uniform law and
bound the tree-homomorphism root marginal against it.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {U : Type*} [Fintype U] [DecidableEq U]

namespace BipartiteHost

variable (h : BipartiteHost U)

/-- The host colour class of colour `b`. -/
noncomputable def classFinset (b : Bool) : Finset U :=
  Finset.univ.filter (fun v : U => h.colour v = b)

/-- The uniform probability law on the colour class `b`. -/
noncomputable def uniformClassLaw (b : Bool) (hne : (h.classFinset b).Nonempty) : FinProb U where
  mass v := if h.colour v = b then 1 / ((h.classFinset b).card : ℝ) else 0
  nonneg v := by
    split_ifs
    · have hcardpos : (0 : ℝ) < ((h.classFinset b).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hne
      exact div_nonneg zero_le_one hcardpos.le
    · exact le_rfl
  sum_eq_one := by
    classical
    have hcardpos : (0 : ℝ) < ((h.classFinset b).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    change (∑ v : U, (if h.colour v = b then 1 / ((h.classFinset b).card : ℝ) else 0)) = 1
    rw [← Finset.sum_filter]
    change (∑ v ∈ h.classFinset b, (1 / ((h.classFinset b).card : ℝ))) = 1
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcardpos.ne']

variable {h}

set_option maxHeartbeats 1000000 in
/-- The root marginal of the random tree homomorphism is dominated by `2κ` times
the uniform law on the prescribed class. -/
theorem treeHomLaw_root_marginal_le_uniformClass
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    {κ : ℝ} (hNr : h.IsNearRegular κ) (hn : 0 < h.n)
    (r : W) (a : U) (hne : (h.classFinset (colH r)).Nonempty) :
    (treeHomLaw H hH colH hcolH h (h.deg_pos_of_nearRegular hNr)
        (h.edge_pos_of_nearRegular hNr hn)).prob
      (Finset.univ.filter (fun f : W → U => f r = a)) ≤
      2 * κ * (h.uniformClassLaw (colH r) hne).mass a := by
  classical
  have hclass_pos : (0 : ℝ) < ((h.classFinset (colH r)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hclass_le_n : ((h.classFinset (colH r)).card : ℝ) ≤ (h.n : ℝ) := by
    have hle : (h.classFinset (colH r)).card ≤ Fintype.card U := Finset.card_le_univ _
    have hn_eq : h.n = Fintype.card U := h.n_eq_card
    rw [hn_eq]
    exact_mod_cast hle
  rw [treeHomLaw_root_marginal H hH colH hcolH h
    (h.deg_pos_of_nearRegular hNr) (h.edge_pos_of_nearRegular hNr hn) r a]
  by_cases hc : h.colour a = colH r
  · rw [if_pos hc]
    change (deg h.G a : ℝ) / (ecard h.G : ℝ) ≤
      2 * κ * (if h.colour a = colH r then
        1 / ((h.classFinset (colH r)).card : ℝ) else 0)
    rw [if_pos hc]
    have hnu : (deg h.G a : ℝ) / (ecard h.G : ℝ) = h.nu a := rfl
    rw [hnu]
    have h1 : h.nu a ≤ 2 * κ / (h.n : ℝ) := h.nu_le hNr hn a
    have h2 : 2 * κ / (h.n : ℝ) ≤
        2 * κ / ((h.classFinset (colH r)).card : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hn) hclass_pos]
      have hmul := mul_le_mul_of_nonneg_left hclass_le_n
        (by linarith [hNr.1] : (0 : ℝ) ≤ 2 * κ)
      linarith
    calc
      h.nu a ≤ 2 * κ / (h.n : ℝ) := h1
      _ ≤ 2 * κ / ((h.classFinset (colH r)).card : ℝ) := h2
      _ = 2 * κ * (1 / ((h.classFinset (colH r)).card : ℝ)) := by ring
  · rw [if_neg hc]
    change (0 : ℝ) ≤ 2 * κ *
      (if h.colour a = colH r then 1 / ((h.classFinset (colH r)).card : ℝ) else 0)
    rw [if_neg hc]
    simp

set_option maxHeartbeats 1000000 in
/-- The ordinary root trial (uniform on the parent's neighbourhood) has density
at most `κ / p` against the uniform law on the prescribed class. -/
lemma hostStep_mass_le_uniformClass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (a b : U) :
    (hostStep B hpos a).mass b ≤
      (κ / B.p) * (B.uniformClassLaw (B.colour b)
        (by
          refine ⟨b, ?_⟩
          simp [BipartiteHost.classFinset])).mass b := by
  classical
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hκpos : 0 < κ := hNr.1
  have hnpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hppos : 0 < B.p := B.p_pos hNr hn hE
  have hclass_pos : (0 : ℝ) < ((B.classFinset (B.colour b)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      (by
        refine ⟨b, ?_⟩
        simp [BipartiteHost.classFinset])
  have hclass_le_n : ((B.classFinset (B.colour b)).card : ℝ) ≤ (B.n : ℝ) := by
    have hle : (B.classFinset (B.colour b)).card ≤ Fintype.card U := Finset.card_le_univ _
    have hn_eq : B.n = Fintype.card U := B.n_eq_card
    rw [hn_eq]
    exact_mod_cast hle
  have hmass : (B.uniformClassLaw (B.colour b)
        (by
          refine ⟨b, ?_⟩
          simp [BipartiteHost.classFinset])).mass b =
      1 / ((B.classFinset (B.colour b)).card : ℝ) := by
    change (if B.colour b = B.colour b then
      1 / ((B.classFinset (B.colour b)).card : ℝ) else 0) = _
    rw [if_pos rfl]
  rw [hmass]
  by_cases hab : B.G.Adj a b
  · rw [hostStep_apply, if_pos hab]
    have h1 : 1 / (deg B.G a : ℝ) ≤ κ / B.avgDegree := by
      simpa [hostStep_apply, hab] using hostStep_mass_le B hpos hNr hn a b
    have hp_eq : B.p = B.avgDegree / (B.n : ℝ) := rfl
    have htarget : κ / B.avgDegree ≤
        (κ / B.p) * (1 / ((B.classFinset (B.colour b)).card : ℝ)) := by
      rw [hp_eq]
      have hcalc : (κ / (B.avgDegree / (B.n : ℝ))) *
          (1 / ((B.classFinset (B.colour b)).card : ℝ)) =
          (κ / B.avgDegree) *
            ((B.n : ℝ) / ((B.classFinset (B.colour b)).card : ℝ)) := by
        field_simp [hdpos.ne', hnpos.ne', hclass_pos.ne']
      rw [hcalc]
      have hratio : 1 ≤ (B.n : ℝ) /
          ((B.classFinset (B.colour b)).card : ℝ) := by
        rw [le_div_iff₀ hclass_pos]
        linarith
      have hnonneg : 0 ≤ κ / B.avgDegree :=
        div_nonneg (le_of_lt hκpos) (le_of_lt hdpos)
      calc
        κ / B.avgDegree = (κ / B.avgDegree) * 1 := by ring
        _ ≤ (κ / B.avgDegree) *
              ((B.n : ℝ) / ((B.classFinset (B.colour b)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hnonneg
    exact h1.trans htarget
  · rw [hostStep_apply, if_neg hab]
    exact mul_nonneg (div_nonneg (le_of_lt hκpos) (le_of_lt hppos))
      (div_nonneg zero_le_one hclass_pos.le)

end BipartiteHost

end LeafCondition
