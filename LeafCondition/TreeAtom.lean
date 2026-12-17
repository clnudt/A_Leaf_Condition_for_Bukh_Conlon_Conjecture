import LeafCondition.TreeLaw
import LeafCondition.HostBounds
import Mathlib

set_option maxHeartbeats 800000

/-!
# Atom bounds for random tree homomorphisms

Pointwise bounds for the law `treeHomLaw` in terms of the host parameters
`n` and `d`.  These are the estimates of Lemma 2.4(v) of the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

lemma tree_ecard_add_one (H : SimpleGraph W) (hH : H.IsTree) :
    ecard H + 1 = Fintype.card W := by
  classical
  rw [ecard]
  exact hH.card_edgeFinset

lemma sum_one_sub_deg (H : SimpleGraph W) (hH : H.IsTree) :
    (∑ w : W, ((1 : ℤ) - (deg H w : ℤ))) = 2 - (Fintype.card W : ℤ) := by
  classical
  have hsumN := sum_deg_eq_two_mul_ecard H
  have hcard := tree_ecard_add_one H hH
  have hsumZ : (∑ w : W, (deg H w : ℤ)) = 2 * (ecard H : ℤ) := by
    rw [← Nat.cast_sum]
    rw [hsumN]
    norm_num
  have hcardZ : (ecard H : ℤ) + 1 = (Fintype.card W : ℤ) := by
    exact_mod_cast hcard
  calc
    (∑ w : W, ((1 : ℤ) - (deg H w : ℤ)))
        = (Fintype.card W : ℤ) - (∑ w : W, (deg H w : ℤ)) := by
          rw [Finset.sum_sub_distrib]
          simp
    _ = 2 - (Fintype.card W : ℤ) := by
          rw [hsumZ]
          omega

lemma one_le_deg_of_tree (H : SimpleGraph W) (hH : H.IsTree)
    (hcard : 2 ≤ Fintype.card W) : ∀ w : W, 1 ≤ deg H w := by
  classical
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmin : H.minDegree = 1 := hH.minDegree_eq_one_of_nontrivial
  intro w
  have hle : H.minDegree ≤ H.degree w := H.minDegree_le_degree w
  have hdeg : deg H w = H.degree w := by
    rw [deg, nbrs_card_eq_degree]
  omega

/-- Pointwise bound for the unnormalised tree-homomorphism weight. -/
lemma rawWeight_le_of_nearRegular
    (H : SimpleGraph W) (hH : H.IsTree) (hcard : 2 ≤ Fintype.card W)
    (B : BipartiteHost V) {κ : ℝ} (hNr : B.IsNearRegular κ)
    (hn : 0 < B.n) (hκ1 : 1 ≤ κ) (f : W → V) :
    rawWeight H B f ≤
      (B.avgDegree / κ) ^ ((2 : ℝ) - (Fintype.card W : ℝ)) := by
  classical
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hposB : ∀ v : V, 0 < deg B.G v := B.deg_pos_of_nearRegular hNr
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hκpos : 0 < κ := by linarith
  have hmpos : 0 < B.avgDegree / κ := div_pos hdpos hκpos
  have hbounds := B.nearRegular_degreeBounds hNr hn
  have hdegH := one_le_deg_of_tree H hH hcard
  have hfactor : ∀ w : W,
      (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ)) ≤
        (B.avgDegree / κ) ^ ((1 : ℤ) - (deg H w : ℤ)) := by
    intro w
    let e : ℤ := (1 : ℤ) - (deg H w : ℤ)
    have heR : (e : ℝ) = 1 - (deg H w : ℝ) := by
      dsimp [e]
      push_cast
      ring
    have hle : e ≤ 0 := by
      have := hdegH w
      dsimp [e]
      omega
    have hleR : (e : ℝ) ≤ 0 := by exact_mod_cast hle
    have hx : (B.avgDegree / κ) ≤ (deg B.G (f w) : ℝ) := (hbounds (f w)).1
    have h := Real.rpow_le_rpow_of_nonpos hmpos hx hleR
    calc
      (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ))
          = (deg B.G (f w) : ℝ) ^ (e : ℝ) := by
            dsimp [e]; exact (Real.rpow_intCast _ _).symm
      _ ≤ (B.avgDegree / κ) ^ (e : ℝ) := by
            simpa [heR] using h
      _ = (B.avgDegree / κ) ^ ((1 : ℤ) - (deg H w : ℤ)) := by
            dsimp [e]; exact Real.rpow_intCast _ _
  unfold rawWeight
  calc
    (∏ w : W, (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ)))
        ≤ ∏ w : W, (B.avgDegree / κ) ^ ((1 : ℤ) - (deg H w : ℤ)) := by
          gcongr with w
          exact hfactor w
    _ = (B.avgDegree / κ) ^ ((2 : ℝ) - (Fintype.card W : ℝ)) := by
          have hsum := sum_one_sub_deg H hH
          have hsumR : (∑ w : W, (((1 : ℤ) - (deg H w : ℤ)) : ℝ)) =
              2 - (Fintype.card W : ℝ) := by
            have := congrArg (fun z : ℤ => (z : ℝ)) hsum
            simpa using this
          have hprod1 :
              (∏ w : W, (B.avgDegree / κ) ^ ((1 : ℤ) - (deg H w : ℤ))) =
                ∏ w : W, (B.avgDegree / κ) ^
                  ((((1 : ℤ) - (deg H w : ℤ)) : ℤ) : ℝ) := by
            refine Finset.prod_congr rfl fun w _ => ?_
            exact (Real.rpow_intCast _ _).symm
          rw [hprod1]
          have hsumprod :
              (B.avgDegree / κ) ^ (∑ w : W, (((1 : ℤ) - (deg H w : ℤ)) : ℝ)) =
                ∏ w : W, (B.avgDegree / κ) ^
                  ((((1 : ℤ) - (deg H w : ℤ)) : ℤ) : ℝ) := by
            simpa using (Real.rpow_sum_of_pos hmpos
              (fun w : W => (((1 : ℤ) - (deg H w : ℤ)) : ℝ)) Finset.univ)
          rw [← hsumprod]
          rw [hsumR]

lemma rpow_div_le_mul {d κ ℓ : ℝ} (hκ1 : 1 ≤ κ) (hκpos : 0 < κ)
    (hdpos : 0 < d) (hℓ : 2 ≤ ℓ) :
    (d / κ) ^ ((2 : ℝ) - ℓ) ≤ d ^ ((2 : ℝ) - ℓ) * κ ^ ℓ := by
  have hdiv : d / κ = d * κ⁻¹ := by ring
  rw [hdiv, Real.mul_rpow (le_of_lt hdpos) (by positivity : 0 ≤ κ⁻¹)]
  have hinv : (κ⁻¹) ^ ((2 : ℝ) - ℓ) = κ ^ (ℓ - 2) := by
    rw [Real.inv_rpow (le_of_lt hκpos)]
    rw [← Real.rpow_neg (le_of_lt hκpos) ((2 : ℝ) - ℓ)]
    congr 1
    ring
  rw [hinv]
  have hpow : κ ^ (ℓ - 2) ≤ κ ^ ℓ := by
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
  exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hdpos) _)

lemma rpow_mixed_eq {n d ℓ : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (2 / (n * d)) * d ^ ((2 : ℝ) - ℓ) = 2 / (n * d ^ (ℓ - 1)) := by
  have h1 : d ^ ((2 : ℝ) - ℓ) = d ^ ((1 : ℝ) - ℓ) * d := by
    rw [show (2 : ℝ) - ℓ = (1 - ℓ) + 1 by ring, Real.rpow_add hd, Real.rpow_one]
  have h2 : d ^ ((1 : ℝ) - ℓ) = (d ^ (ℓ - 1))⁻¹ := by
    rw [show (1 : ℝ) - ℓ = -(ℓ - 1) by ring, Real.rpow_neg (le_of_lt hd)]
  rw [h1, h2]
  have hpowpos : 0 < d ^ (ℓ - 1) := Real.rpow_pos_of_pos hd _
  field_simp [ne_of_gt hn, ne_of_gt hd, ne_of_gt hpowpos]

lemma treeHomLaw_apply (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v) (B : BipartiteHost V)
    (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G) (f : W → V) :
    (treeHomLaw H hH colH hcolH B hpos hE).mass f =
      treeHomMass H colH B f / (ecard B.G : ℝ) := rfl

/-- The atom bound of Lemma 2.4(v) for the full tree. -/
lemma treeHomLaw_mass_le (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v) (B : BipartiteHost V)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hcard : 2 ≤ Fintype.card W) (hκ1 : 1 ≤ κ) (f : W → V) :
    (treeHomLaw H hH colH hcolH B (B.deg_pos_of_nearRegular hNr)
        (B.edge_pos_of_nearRegular hNr hn)).mass f ≤
      2 * (κ : ℝ) ^ (Fintype.card W : ℝ) /
        ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card W : ℝ) - 1)) := by
  classical
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hκpos : 0 < κ := by linarith
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hℓR : (2 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hcard
  have hre : (1 / (ecard B.G : ℝ)) = 2 / ((B.n : ℝ) * B.avgDegree) := by
    rw [BipartiteHost.avgDegree]
    field_simp [ne_of_gt hnR]
  rw [treeHomLaw_apply]
  unfold treeHomMass
  split_ifs with hch
  · have hw := rawWeight_le_of_nearRegular H hH hcard B hNr hn hκ1 f
    have hstep : (B.avgDegree / κ) ^ ((2 : ℝ) - (Fintype.card W : ℝ)) ≤
        B.avgDegree ^ ((2 : ℝ) - (Fintype.card W : ℝ)) *
          κ ^ (Fintype.card W : ℝ) :=
      rpow_div_le_mul hκ1 hκpos hdpos hℓR
    have hprod := hw.trans hstep
    have hden_nonneg : 0 ≤ (ecard B.G : ℝ) := Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right hprod hden_nonneg
    have hre' : (2 / ((B.n : ℝ) * B.avgDegree)) *
        B.avgDegree ^ ((2 : ℝ) - (Fintype.card W : ℝ)) =
        2 / ((B.n : ℝ) * B.avgDegree ^ ((Fintype.card W : ℝ) - 1)) :=
      rpow_mixed_eq hnR hdpos
    calc
      rawWeight H B f / (ecard B.G : ℝ)
          ≤ (B.avgDegree ^ ((2 : ℝ) - (Fintype.card W : ℝ)) *
              κ ^ (Fintype.card W : ℝ)) / (ecard B.G : ℝ) := hdiv
      _ = (2 / ((B.n : ℝ) * B.avgDegree)) *
              (B.avgDegree ^ ((2 : ℝ) - (Fintype.card W : ℝ)) *
                κ ^ (Fintype.card W : ℝ)) := by
            rw [← hre]
            field_simp
      _ = (2 / ((B.n : ℝ) * B.avgDegree)) *
              B.avgDegree ^ ((2 : ℝ) - (Fintype.card W : ℝ)) *
                κ ^ (Fintype.card W : ℝ) := by ring
      _ = (2 / ((B.n : ℝ) * B.avgDegree ^ ((Fintype.card W : ℝ) - 1))) *
                κ ^ (Fintype.card W : ℝ) := by
            rw [hre']
      _ = 2 * (κ : ℝ) ^ (Fintype.card W : ℝ) /
            ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card W : ℝ) - 1)) := by
            field_simp
  · have hnonneg : (0 : ℝ) ≤
        2 * (κ : ℝ) ^ (Fintype.card W : ℝ) /
          ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card W : ℝ) - 1)) := by
      positivity
    simpa using hnonneg

end LeafCondition
