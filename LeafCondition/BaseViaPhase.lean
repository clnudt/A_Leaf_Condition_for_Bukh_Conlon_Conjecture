import LeafCondition.StarBase
import LeafCondition.PhaseUpdate
import Mathlib

/-!
# The star base case via the terminal phase machinery

This file gives an independent proof of the embedding proposition in the
case `m = 1`, using the terminal phase construction of `PhaseUpdate`.  It is
not needed by the current proof of Proposition 2.8 (which uses the direct
counting argument in `StarBase`), but it records that the terminal phase
machinery recovers the base case and provides a template for the parameter
choice in the general phase step.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

section StarViaPhase

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma two_le_card_V_of_m_eq_one (hm : rt.m = 1) : 2 ≤ Fintype.card V := by
  have hIcard : rt.I.card = 1 := by simpa [LeafRootedTree.m] using hm
  have hRpos : 0 < rt.R.card := Finset.card_pos.mpr rt.R_nonempty
  have hcover : rt.I ∪ rt.R = (Finset.univ : Finset V) := by
    rw [Finset.union_comm]
    exact rt.univ_eq_union
  have hdisj : Disjoint rt.I rt.R := rt.R_disjoint_I.symm
  have hcard : Fintype.card V = rt.I.card + rt.R.card := by
    have h := congrArg Finset.card hcover
    rw [Finset.card_union_of_disjoint hdisj] at h
    exact h.symm
  omega

lemma initialPredictionEvent_single (hm : rt.m = 1) (v : ↥rt.I)
    (q : (↥rt.R → U) → U) :
    rt.initialPredictionEvent (fun w (_ : ↥rt.I) => q w) =
      Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = q ω.2) := by
  classical
  have hIcard : rt.I.card = 1 := by simpa [LeafRootedTree.m] using hm
  obtain ⟨c, hI⟩ := Finset.card_eq_one.mp hIcard
  haveI : Subsingleton ↥rt.I := rt.inner_subsingleton hI
  ext ω
  rw [rt.mem_initialPredictionEvent]
  constructor
  · intro h
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [h]
  · intro h
    rw [Finset.mem_filter] at h
    funext u
    have hu : u = v := Subsingleton.elim u v
    rw [hu]
    exact h.2

lemma initialAcceptanceEvent_singleAtom_le (hm : rt.m = 1)
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (hE : 0 < ecard B.G)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ : 1 ≤ κ)
    (v : ↥rt.I) (q : (↥rt.R → U) → U) :
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob
      (rt.initialAcceptanceEvent B ∩
        Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = q ω.2))
    ≤ 2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) := by
  classical
  have hcardV : 2 ≤ Fintype.card V := rt.two_le_card_V_of_m_eq_one hm
  let g : (↥rt.R → U) → (↥rt.I → U) := fun w _ => q w
  have hev : rt.initialPredictionEvent g =
      Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = q ω.2) :=
    rt.initialPredictionEvent_single hm v q
  have hsubset : rt.initialAcceptanceEvent B ∩
        Finset.univ.filter (fun ω : rt.Sample U => ω.1 v = q ω.2)
      ⊆ rt.initialPredictionEvent g := by
    rw [hev]
    exact Finset.inter_subset_right
  have hle :=
    (rt.innerPhaseLaw B hpos hE rt.I (rt.initialKernel B hn)).prob_mono hsubset
  have hpred := rt.innerPhaseLaw_predictionEvent_le B hpos hE
    (rt.initialKernel B hn) hNr hn hκ hcardV g
  exact hle.trans hpred

theorem proposition_2_8_of_m_eq_one_via_phase
    (rt : LeafRootedTree V) (hm : rt.m = 1) {lam : ℝ} (hlam : 1 < lam)
    (hadm : rt.IsAdmissible lam) (k : ℕ) (hk : 0 < k)
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ n0 : ℕ, ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (B : BipartiteHost W),
        B.IsNearRegular κ → n0 ≤ B.n → M0 ≤ (B.n : ℝ) * (B.p ^ lam) →
        HasClassPreservingCopy rt k B := by
  classical
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hIcard : rt.I.card = 1 := by simpa [LeafRootedTree.m] using hm
  obtain ⟨c, hI⟩ := Finset.card_eq_one.mp hIcard
  let Cκ : ℝ := 2 * (κ : ℝ) ^ (Fintype.card V : ℝ)
  have hCκpos : 0 < Cκ := by
    dsimp only [Cκ]
    exact mul_pos zero_lt_two (Real.rpow_pos_of_pos hκpos _)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlampos : (0 : ℝ) < lam := by linarith
  let M0 : ℝ := 4 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 +
    64 * Cκ * ((k : ℝ) + lam) + 1
  have hM0_ge_accept : 4 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ M0 := by
    dsimp only [M0]
    have hterm : 0 ≤ 64 * Cκ * ((k : ℝ) + lam) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCκpos))
        (by linarith)
    nlinarith
  have hM0_ge_pack : 64 * Cκ * ((k : ℝ) + lam) ≤ M0 := by
    dsimp only [M0]
    have hterm : 0 ≤ 4 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
      positivity
    nlinarith
  have hM0pos : 0 < M0 := by
    dsimp only [M0]
    have hterm : 0 ≤ 64 * Cκ * ((k : ℝ) + lam) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCκpos))
        (by linarith)
    have hbase : 0 < 4 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 + 1 := by
      positivity
    nlinarith
  refine ⟨1, M0, hM0pos, ?_⟩
  intro W _ _ B hNr hn hM
  have hnpos : 0 < B.n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hnpos
  have hE : 0 < ecard B.G := B.edge_pos_of_nearRegular hNr hnpos
  have hpos : ∀ v : W, 0 < LeafCondition.deg B.G v := by
    rcases hNr with ⟨_, δ, hδpos, hδle, _⟩
    intro v
    have h : (0 : ℝ) < (LeafCondition.deg B.G v : ℝ) :=
      lt_of_lt_of_le hδpos (hδle v)
    exact_mod_cast h
  have hp_pos : (0 : ℝ) < B.p := B.p_pos hNr hnpos hE
  have hp_le_one : B.p ≤ 1 := B.p_le_one hnpos
  have hd_eq : B.avgDegree = (B.n : ℝ) * B.p := by
    simp only [BipartiteHost.p]
    field_simp [ne_of_gt hnR]
  have hp_lam_le_p : B.p ^ lam ≤ B.p := by
    have hlam_ge_one : (1 : ℝ) ≤ lam := le_of_lt hlam
    have h := Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one hlam_ge_one
    simpa [Real.rpow_one] using h
  have hM_le_avg : (B.n : ℝ) * (B.p ^ lam) ≤ B.avgDegree := by
    calc
      (B.n : ℝ) * (B.p ^ lam) ≤ (B.n : ℝ) * B.p :=
        mul_le_mul_of_nonneg_left hp_lam_le_p (le_of_lt hnR)
      _ = B.avgDegree := hd_eq.symm
  let M : ℝ := (B.n : ℝ) * (B.p ^ lam)
  have hMpos : 0 < M := by
    dsimp only [M]
    exact mul_pos hnR (Real.rpow_pos_of_pos hp_pos _)
  have hM_ge : M0 ≤ M := hM
  have havg_ge : 4 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ B.avgDegree :=
    le_trans hM0_ge_accept (le_trans hM_ge hM_le_avg)
  have hAprob : (1 : ℝ) / 2 ≤
      (rt.terminalLaw B hpos hE).prob (rt.initialAcceptanceEvent B) := by
    change (1 : ℝ) / 2 ≤
      (rt.innerPhaseLaw B hpos hE ∅ (rt.ordinaryRootKernel B hpos)).prob
        (rt.initialAcceptanceEvent B)
    rw [rt.innerPhaseLaw_empty_ordinary_eq_initial B hpos hE hnpos]
    have hbase := rt.initialAcceptanceEvent_prob_ge B hpos hE hNr hnpos hκ
    have hden : (0 : ℝ) < B.avgDegree := by
      have hV : (0 : ℝ) < (Fintype.card V : ℝ) := by
        obtain ⟨u, _⟩ := rt.I_nonempty
        have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        exact_mod_cast hposV
      have hposTerm : (0 : ℝ) < 4 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
        positivity
      linarith
    have hbound : 2 * (κ : ℝ) * (Fintype.card V : ℝ) ^ 2 / B.avgDegree ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [havg_ge]
    linarith
  let η : ℝ := Cκ / M
  have hηpos : 0 < η := by
    dsimp only [η]
    exact div_pos hCκpos hMpos
  let δ : ℝ := 8 * η
  let τ : ℝ := 1 / 8
  let cH : ℝ := 1 / 2
  have hRle : (rt.R.card : ℝ) ≤ lam := rt.R_card_le_of_admissible hm hI hadm
  have heT_le_lam : (rt.eT : ℝ) ≤ lam := by
    rw [rt.eT_eq_R_card_of_m_eq_one hm]
    exact hRle
  have hUnsel : ∀ (v : ↥rt.I) (q : (↥rt.R → W) → W),
      (rt.terminalLaw B hpos hE).prob
        (rt.initialAcceptanceEvent B ∩
          Finset.univ.filter (fun ω : rt.Sample W => ω.1 v = q ω.2)) ≤ η := by
    intro v q
    change (rt.innerPhaseLaw B hpos hE ∅ (rt.ordinaryRootKernel B hpos)).prob
      (rt.initialAcceptanceEvent B ∩
        Finset.univ.filter (fun ω : rt.Sample W => ω.1 v = q ω.2)) ≤ η
    rw [rt.innerPhaseLaw_empty_ordinary_eq_initial B hpos hE hnpos]
    have h1 := rt.initialAcceptanceEvent_singleAtom_le (U := W) hm B hpos hE
      hNr hnpos hκ v q
    have hnpow : (B.n : ℝ) ^ (rt.m : ℝ) = B.n := by
      rw [hm]
      simp
    have hp_eT_ge_lam : B.p ^ lam ≤ (B.p : ℝ) ^ (rt.eT : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one heT_le_lam
    have hM_le_den : M ≤ (B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ) := by
      dsimp only [M]
      rw [hnpow]
      exact mul_le_mul_of_nonneg_left hp_eT_ge_lam (le_of_lt hnR)
    have h2 : 2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) ≤ η := by
      dsimp only [η, Cκ]
      exact div_le_div_of_nonneg_left hCκpos.le hMpos hM_le_den
    exact h1.trans h2
  have hcardI : (Fintype.card ↥rt.I : ℝ) = 1 := by
    rw [Fintype.card_coe]
    exact_mod_cast hIcard
  have hratio : η / δ = 1 / 8 := by
    dsimp only [δ]
    field_simp [ne_of_gt hηpos]
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hτ : 0 < τ := by
    dsimp only [τ]
    norm_num
  have hcH : 0 < cH := by
    dsimp only [cH]
    norm_num
  have hsmall : (Fintype.card ↥rt.I : ℝ) * η / δ + τ ≤ cH / 2 := by
    rw [hcardI]
    simp only [one_mul]
    rw [hratio]
    dsimp only [τ, cH]
    norm_num
  have hη_bound : η * (64 * ((k : ℝ) + lam)) ≤ 1 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
    have hM_ge_pack : 64 * Cκ * ((k : ℝ) + lam) ≤ M :=
      le_trans hM0_ge_pack hM_ge
    nlinarith [hM_ge_pack]
  have hpack : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (k : ℝ) +
      (Fintype.card ↥rt.I : ℝ) * δ * (rt.R.card : ℝ) ≤ τ := by
    rw [hcardI]
    dsimp only [δ, τ]
    ring_nf
    nlinarith [hη_bound, hRle, hkR, hlampos]
  exact rt.terminalPhaseCopy_from_H (B := B) (hpos := hpos) (hE := hE)
    (hn := hnpos) (H := rt.initialAcceptanceEvent B) (δ := δ) (τ := τ)
    (cH := cH) (η := η) (k := k)
    (hH_sub := Finset.Subset.refl _) (hHpos := hAprob) (hcH := hcH)
    (hUnsel := hUnsel) (hδ := hδ) (hτ := hτ) (hsmall := hsmall)
    (hk := hk) (hpack := hpack)

end LeafRootedTree

end StarViaPhase

end LeafCondition
