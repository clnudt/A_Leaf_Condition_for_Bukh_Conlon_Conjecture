import LeafCondition.Axioms
import LeafCondition.Embedding
import LeafCondition.TreeCounts
import LeafCondition.Balance
import Mathlib

/-!
# Deduction of Theorem 1.3 from the embedding proposition

This file contains the reduction in Section 4 of the paper: the exact
regularisation theorem plus the embedding proposition yield the Turán upper
bound.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

/-- The balancedness and root-degree hypotheses make `T` `ρ`-admissible. -/
lemma admissible_of_balanced (rt : LeafRootedTree V) (hbal : rt.Balanced)
    (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) : rt.IsAdmissible rt.rho := by
  refine ⟨rt.one_lt_rho hdeg, hdeg, ?_⟩
  intro C hC _ _
  exact (rt.balanced_iff_eS.mp hbal) C hC

/-- For any positive `M0` and `ρ > 1` one can choose a constant `C` with
`(C/5)^ρ ≥ M0`. -/
lemma exists_C_of_M0 {M0 ρ : ℝ} (hM0 : 0 < M0) (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 < C ∧ M0 ≤ (C / 5) ^ ρ := by
  let B : ℝ := max 1 M0
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBM : M0 ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  refine ⟨5 * B, mul_pos (by norm_num) hBpos, ?_⟩
  have hdiv : (5 * B) / 5 = B := by ring
  rw [hdiv]
  calc
    M0 ≤ B := hBM
    _ = B ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ ≤ B ^ ρ := Real.rpow_le_rpow_of_exponent_le hB1 hρ.le

/-- An edge lower bound implies an average-degree lower bound. -/
lemma avgDegree_ge_of_edges {n : ℕ} (B : BipartiteHost (Fin n)) {C η : ℝ}
    (hn : 0 < n) (hedge : (C / 10) * (n : ℝ) ^ (1 + η) ≤ (ecard B.G : ℝ)) :
    (C / 5) * (n : ℝ) ^ η ≤ B.avgDegree := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpow : (n : ℝ) ^ (1 + η) = (n : ℝ) ^ η * (n : ℝ) := by
    rw [show (1 + η) = η + 1 by ring, Real.rpow_add hnR, Real.rpow_one]
  have hBn : B.n = n := by simp [BipartiteHost.n]
  rw [BipartiteHost.avgDegree, hBn, le_div_iff₀ hnR]
  calc
    (C / 5) * (n : ℝ) ^ η * (n : ℝ) = (C / 5) * ((n : ℝ) ^ η * (n : ℝ)) := by ring
    _ = (C / 5) * (n : ℝ) ^ (1 + η) := by rw [hnpow]
    _ ≤ 2 * (ecard B.G : ℝ) := by linarith

/-- From the average-degree lower bound and `η = 1 - 1/ρ` one gets the
`M = n p^ρ` lower bound. -/
lemma M_ge_of_degree_bound {C η ρ n d : ℝ} (hC : 0 < C) (hn : 0 < n) (hρ : 1 < ρ)
    (hη : η = 1 - 1 / ρ) (hd : (C / 5) * n ^ η ≤ d) :
    (C / 5) ^ ρ ≤ n * (d / n) ^ ρ := by
  have hC5 : 0 < C / 5 := by positivity
  have hn_sub : n ^ (η - 1) = n ^ η / n := by
    rw [Real.rpow_sub hn η 1, Real.rpow_one]
  have hdiv : (C / 5) * n ^ η / n ≤ d / n :=
    div_le_div_of_nonneg_right hd (le_of_lt hn)
  have hstep : (C / 5) * n ^ (η - 1) ≤ d / n := by
    rw [hn_sub, ← mul_div_assoc]
    exact hdiv
  have hx_nonneg : 0 ≤ (C / 5) * n ^ (η - 1) :=
    mul_nonneg (le_of_lt hC5) (Real.rpow_nonneg (le_of_lt hn) _)
  have hρpos : 0 < ρ := by linarith
  have hpow : ((C / 5) * n ^ (η - 1)) ^ ρ ≤ (d / n) ^ ρ :=
    Real.rpow_le_rpow hx_nonneg hstep (le_of_lt hρpos)
  have hexp : (η - 1) * ρ = -1 := by
    rw [hη]
    field_simp [ne_of_gt hρpos]
    ring
  have hC5_nonneg : 0 ≤ C / 5 := le_of_lt hC5
  have hnsub_nonneg : 0 ≤ n ^ (η - 1) := Real.rpow_nonneg (le_of_lt hn) _
  have hleft : ((C / 5) * n ^ (η - 1)) ^ ρ = (C / 5) ^ ρ * n⁻¹ := by
    rw [Real.mul_rpow hC5_nonneg hnsub_nonneg]
    congr 1
    rw [← Real.rpow_mul (le_of_lt hn), hexp, Real.rpow_neg_one]
  have hrewrite : n * ((C / 5) ^ ρ * n⁻¹) = (C / 5) ^ ρ := by
    have : n * n⁻¹ = (1 : ℝ) := mul_inv_cancel₀ (ne_of_gt hn)
    calc
      n * ((C / 5) ^ ρ * n⁻¹) = (C / 5) ^ ρ * (n * n⁻¹) := by ring
      _ = (C / 5) ^ ρ := by rw [this, mul_one]
  rw [← hrewrite]
  rw [← hleft]
  exact mul_le_mul_of_nonneg_left hpow (le_of_lt hn)

theorem theorem_1_3_deduction (rt : LeafRootedTree V)
    (hbal : rt.Balanced) (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) :
    ∀ k : ℕ, 0 < k →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ => (SimpleGraph.extremalNumber N (rt.blowup k) : ℝ))
        (fun N : ℕ => (N : ℝ) ^ (2 - 1 / rt.rho)) := by
  intro k hk
  have hρ : 1 < rt.rho := rt.one_lt_rho hdeg
  have hρpos : 0 < rt.rho := by linarith
  let η : ℝ := 1 - 1 / rt.rho
  have hη0 : 0 < η := by
    have hrecip_lt_one : 1 / rt.rho < 1 := by
      rw [div_lt_iff₀ hρpos]
      linarith
    dsimp [η]
    linarith
  have hη1 : η < 1 := by
    have hrecip_pos : 0 < 1 / rt.rho := one_div_pos.mpr hρpos
    dsimp [η]
    linarith
  have hη1p : 1 + η = 2 - 1 / rt.rho := by
    dsimp [η]
    ring
  have hAdm : rt.IsAdmissible rt.rho := admissible_of_balanced rt hbal hdeg
  obtain ⟨β, hβpos, hReg⟩ := exact_regularisation hη0 hη1
  obtain ⟨n0, M0, hM0pos, hprop⟩ :=
    proposition_2_8 rt hρ hAdm k hk (1 : ℝ) (by norm_num)
  obtain ⟨C0, hC0pos, hC0ge⟩ := exists_C_of_M0 hM0pos hρ
  let C : ℝ := C0 / (10 * β)
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hβC : β * C = C0 / 10 := by
    dsimp [C]
    field_simp [ne_of_gt hβpos]
  obtain ⟨N0, hN0⟩ := hReg hCpos
  have hNpowT : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβpos).comp tendsto_natCast_atTop_atTop
  have hNpow : ∀ᶠ N : ℕ in Filter.atTop, (n0 : ℝ) ≤ (N : ℝ) ^ β :=
    hNpowT.eventually_ge_atTop (n0 : ℝ)
  have hNN0 : ∀ᶠ N : ℕ in Filter.atTop, N0 ≤ N :=
    Filter.eventually_ge_atTop N0
  have hN1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N :=
    Filter.eventually_ge_atTop 1
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (SimpleGraph.extremalNumber N (rt.blowup k) : ℝ) ≤ C * (N : ℝ) ^ (1 + η) := by
    filter_upwards [hNN0, hNpow, hN1] with N hN0le hNpowle hN1le
    have hm_nonneg : 0 ≤ C * (N : ℝ) ^ (1 + η) := by positivity
    have hle : SimpleGraph.extremalNumber N (rt.blowup k) ≤ C * (N : ℝ) ^ (1 + η) := by
      have hiff := (SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin N)
        (H := rt.blowup k) (m := C * (N : ℝ) ^ (1 + η)) hm_nonneg)
      have hle' : SimpleGraph.extremalNumber (Fintype.card (Fin N)) (rt.blowup k) ≤
          C * (N : ℝ) ^ (1 + η) := by
        rw [hiff]
        intro G _ hfree
        by_contra hnotle
        push_neg at hnotle
        have hge : C * (N : ℝ) ^ (1 + η) ≤ (ecard G : ℝ) := by
          have hec : (ecard G : ℝ) = (G.edgeFinset.card : ℝ) := by
            have hnat : ecard G = G.edgeFinset.card := by
              unfold ecard
              congr 1
              ext e
              simp
            exact_mod_cast hnat
          linarith
        obtain ⟨n, B, ι, hι, hn_ge, hedge, hnear⟩ := hN0 N hN0le G hge
        have hNge1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1le
        have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ β := by
          exact Real.one_le_rpow hNge1R (le_of_lt hβpos)
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := le_trans hNpow1 hn_ge
        have hnposR : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1R
        have hnpos : 0 < n := by exact_mod_cast hnposR
        have hn0R : (n0 : ℝ) ≤ (n : ℝ) := le_trans hNpowle hn_ge
        have hn0 : n0 ≤ n := by exact_mod_cast hn0R
        rw [hβC] at hedge
        have hdegBound : (C0 / 5) * (n : ℝ) ^ η ≤ B.avgDegree :=
          avgDegree_ge_of_edges B hnpos hedge
        have hMbound : (C0 / 5) ^ rt.rho ≤
            (n : ℝ) * (B.avgDegree / (n : ℝ)) ^ rt.rho :=
          M_ge_of_degree_bound (C := C0) (η := η) (ρ := rt.rho) (n := (n : ℝ))
            (d := B.avgDegree) hC0pos hnposR hρ rfl hdegBound
        have hBn : B.n = n := by simp [BipartiteHost.n]
        have hM : M0 ≤ (B.n : ℝ) * (B.p ^ rt.rho) := by
          calc
            M0 ≤ (C0 / 5) ^ rt.rho := hC0ge
            _ ≤ (n : ℝ) * (B.avgDegree / (n : ℝ)) ^ rt.rho := hMbound
            _ = (B.n : ℝ) * (B.p ^ rt.rho) := by
                  rw [hBn, BipartiteHost.p, hBn]
        have hcopy : HasClassPreservingCopy rt k B :=
          hprop (Fin n) B hnear (by rw [hBn]; exact hn0) hM
        have hcont : SimpleGraph.IsContained (rt.blowup k) G :=
          HasClassPreservingCopy.isContained rt k ι hι hcopy
        exact hfree hcont
      simpa [Fintype.card_fin] using hle'
    exact_mod_cast hle
  have hbig : Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ => (SimpleGraph.extremalNumber N (rt.blowup k) : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 + η)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hev] with N hN
    have hx0 : 0 ≤ (SimpleGraph.extremalNumber N (rt.blowup k) : ℝ) := by positivity
    have hy0 : 0 ≤ (N : ℝ) ^ (1 + η) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0, abs_of_nonneg hy0]
    exact hN
  rw [← hη1p]
  exact hbig

end LeafCondition
