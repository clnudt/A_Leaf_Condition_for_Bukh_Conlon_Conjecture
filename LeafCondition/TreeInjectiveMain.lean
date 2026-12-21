import LeafCondition.TreeInjective
import LeafCondition.TreeSubtreeAtom
import LeafCondition.HostStep
import LeafCondition.ProbExtra
import Mathlib

/-!
# The injectivity/avoidance bound for arbitrary trees

Strong induction on the number of vertices using a leaf split.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- Lemma 2.4(vi): a random tree homomorphism is injective and avoids `F` with
probability at least `1 - 2 κ (v(H))^2 (|F|+1)/d`. -/
theorem treeHomLaw_good_prob (V : Type*) [Fintype V] [DecidableEq V] :
      ∀ n, 1 ≤ n → ∀ (W : Type*) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      (hH : H.IsTree) → ∀ (hcard : Fintype.card W = n) (colH : W → Bool)
      (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
      (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
      {κ : ℝ}, B.IsNearRegular κ → ∀ (hn : 0 < B.n) (hκ1 : 1 ≤ κ) (F : Finset V),
      1 - 2 * (κ : ℝ) * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1) / B.avgDegree ≤
        (treeHomLaw H hH colH hcolH B hpos hE).prob
          (Finset.univ.filter (fun f : W → V => IsGood H colH B F f)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnpos W _ _ H hH hcard colH hcolH B hpos hE κ hNr hn hκ1 F
    by_cases hn1 : n = 1
    · have hcard1 : Fintype.card W = 1 := by rw [hcard, hn1]
      simpa [hn1] using
        (treeHomLaw_good_prob_one H hH colH hcolH B hpos hE hNr hn hκ1 hcard1 F)
    · have hn2 : 2 ≤ n := by omega
      let m : ℕ := n - 1
      have hmpos : 1 ≤ m := by dsimp [m]; omega
      have hmlt : m < n := by dsimp [m]; omega
      have hm_succ : m + 1 = n := by dsimp [m]; omega
      have hNontriv : Nontrivial W := by
        apply Fintype.one_lt_card_iff_nontrivial.mp
        rw [hcard]
        omega
      haveI : Nontrivial W := hNontriv
      obtain ⟨l, hl_deg⟩ := hH.exists_vert_degree_one_of_nontrivial
      have hdeg_l : deg H l = 1 := by simpa [deg_eq_degree] using hl_deg
      obtain ⟨p, hp_adj, hp_unique⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl_deg
      have hH' : (H.induce ({l}ᶜ : Set W)).IsTree := by
        refine ⟨?_, ?_⟩
        · exact hH.connected.induce_compl_singleton_of_degree_eq_one hl_deg
        · exact hH.isAcyclic.induce _
      have hcard' : Fintype.card ↥({l}ᶜ : Set W) = m := by
        have h' : Fintype.card {x : W // ¬ (x = l)} = Fintype.card W - 1 := by
          have h := Fintype.card_subtype_compl (fun x : W => x = l)
          rw [Fintype.card_subtype_eq l] at h
          exact h
        change Fintype.card {x : W // ¬ (x = l)} = m
        rw [h', hcard]
      let H' : SimpleGraph ↥({l}ᶜ : Set W) := H.induce ({l}ᶜ : Set W)
      let colH' : ↥({l}ᶜ : Set W) → Bool := fun x => colH x.1
      have hcolH' : ∀ {x y : ↥({l}ᶜ : Set W)}, H'.Adj x y → colH' x ≠ colH' y := by
        intro x y hxy
        exact hcolH hxy
      have hIH := ih m hmlt hmpos (W := ↥({l}ᶜ : Set W)) (H := H')
        hH' hcard' colH' hcolH' B hpos hE (κ := κ) hNr hn hκ1 F
      let μ := treeHomLaw H hH colH hcolH B hpos hE
      let μ' := treeHomLaw H' hH' colH' hcolH' B hpos hE
      let G : Finset (W → V) :=
        Finset.univ.filter (fun f : W → V => IsGood H colH B F f)
      let G' : Finset (↥({l}ᶜ : Set W) → V) :=
        Finset.univ.filter (fun h : ↥({l}ᶜ : Set W) → V => IsGood H' colH' B F h)
      let parImage : (↥({l}ᶜ : Set W) → V) → V := fun h =>
        h ⟨p, by simpa using hp_adj.ne.symm⟩
      let S : (↥({l}ᶜ : Set W) → V) → ℝ := fun h =>
        ∑ b : V, if IsGood H colH B F (extendLeafFun l h b) then
          (if B.G.Adj b (parImage h) then
            1 / (deg B.G (parImage h) : ℝ) else 0)
        else 0
      let A0 : ℝ := 2 * (κ : ℝ) * (m : ℝ) ^ 2 * ((F.card : ℝ) + 1)
      let B0 : ℝ := ((F.card : ℝ) + (m : ℝ)) * (κ : ℝ)
      let T0 : ℝ := 2 * (κ : ℝ) * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1)
      have hS_nonneg : ∀ h : ↥({l}ᶜ : Set W) → V, 0 ≤ S h := by
        intro h
        refine Finset.sum_nonneg fun b _ => ?_
        by_cases hg : IsGood H colH B F (extendLeafFun l h b)
        · rw [if_pos hg]
          by_cases hab : B.G.Adj b (parImage h)
          · rw [if_pos hab]
            exact div_nonneg zero_le_one (Nat.cast_nonneg _)
          · rw [if_neg hab]
        · rw [if_neg hg]
      have hprob_eq :
          μ.prob G = ∑ h : ↥({l}ᶜ : Set W) → V, μ'.mass h * S h := by
        have h1 : μ.prob G =
            ∑ f : W → V, if IsGood H colH B F f then μ.mass f else 0 := by
          dsimp [G]
          rw [FinProb.prob, Finset.sum_filter]
        have h2 : (∑ f : W → V, if IsGood H colH B F f then μ.mass f else 0) =
            ∑ h : ↥({l}ᶜ : Set W) → V, ∑ b : V,
              if IsGood H colH B F (extendLeafFun l h b) then
                μ.mass (extendLeafFun l h b) else 0 := by
          have hsplit : (∑ f : W → V, if IsGood H colH B F f then μ.mass f else 0) =
              ∑ gb : (↥({l}ᶜ : Set W) → V) × V,
                if IsGood H colH B F (extendLeafFun l gb.1 gb.2) then
                  μ.mass (extendLeafFun l gb.1 gb.2) else 0 := by
            refine Fintype.sum_equiv (leafSplitEquiv (V := V) l) _ _ ?_
            intro f
            simp [leafSplitEquiv]
          rw [hsplit, Fintype.sum_prod_type]
        have h3 : ∀ h : ↥({l}ᶜ : Set W) → V,
            (∑ b : V, if IsGood H colH B F (extendLeafFun l h b) then
                μ.mass (extendLeafFun l h b) else 0) =
              μ'.mass h * S h := by
          intro h
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hg : IsGood H colH B F (extendLeafFun l h b)
          · have hm := treeHomLaw_extendLeaf_mass H hH colH hcolH B hpos hE
                hp_adj hp_unique hdeg_l hH' h b
            simpa [hg, μ, μ', parImage, H', colH'] using hm
          · simp [hg]
        rw [h1, h2]
        refine Finset.sum_congr rfl fun h _ => h3 h
      have hS_ge : ∀ h ∈ G', 1 - B0 / B.avgDegree ≤ S h := by
        intro h hh
        have hgood : IsGood H' colH' B F h := (Finset.mem_filter.mp hh).2
        have h := sum_good_extend_ge H colH hcolH B hpos hp_adj hp_unique hdeg_l
          hNr hn F h hgood (a := h ⟨p, by simpa using hp_adj.ne.symm⟩) rfl
        simpa [S, B0, parImage, hcard'] using h
      have hIH' : 1 - A0 / B.avgDegree ≤ μ'.prob G' := by
        simpa [A0, μ', G', H', colH'] using hIH
      have hG'_max : max 0 (1 - A0 / B.avgDegree) ≤ μ'.prob G' := by
        exact max_le (FinProb.prob_nonneg μ' G') hIH'
      have hS_max : ∀ h ∈ G', max 0 (1 - B0 / B.avgDegree) ≤ S h := by
        intro h hh
        exact max_le (hS_nonneg h) (hS_ge h hh)
      have hsum_ge : max 0 (1 - B0 / B.avgDegree) * μ'.prob G' ≤
          ∑ h ∈ G', μ'.mass h * S h := by
        have hsum_mul : max 0 (1 - B0 / B.avgDegree) * μ'.prob G' =
            ∑ h ∈ G', μ'.mass h * max 0 (1 - B0 / B.avgDegree) := by
          rw [FinProb.prob, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        rw [hsum_mul]
        refine Finset.sum_le_sum fun h hh => ?_
        exact mul_le_mul_of_nonneg_left (hS_max h hh) (FinProb.mass_nonneg μ' h)
      have hsum_split : (∑ h : ↥({l}ᶜ : Set W) → V, μ'.mass h * S h) =
          (∑ h ∈ G', μ'.mass h * S h) +
            ∑ h ∈ Finset.univ \ G', μ'.mass h * S h := by
        have h := Finset.sum_sdiff (Finset.subset_univ G')
          (f := fun h => μ'.mass h * S h)
        linarith
      have hcomp_nonneg : 0 ≤ ∑ h ∈ Finset.univ \ G', μ'.mass h * S h := by
        refine Finset.sum_nonneg fun h _ => ?_
        exact mul_nonneg (FinProb.mass_nonneg μ' h) (hS_nonneg h)
      have hprob_ge :
          max 0 (1 - B0 / B.avgDegree) * max 0 (1 - A0 / B.avgDegree) ≤
            μ.prob G := by
        rw [hprob_eq, hsum_split]
        have hmaxB_nonneg : 0 ≤ max 0 (1 - B0 / B.avgDegree) := le_max_left _ _
        have h4 : max 0 (1 - B0 / B.avgDegree) * max 0 (1 - A0 / B.avgDegree) ≤
            max 0 (1 - B0 / B.avgDegree) * μ'.prob G' :=
          mul_le_mul_of_nonneg_left hG'_max hmaxB_nonneg
        linarith [hsum_ge, hcomp_nonneg, h4]
      have hκnonneg : (0 : ℝ) ≤ κ := le_of_lt hNr.1
      have hFnonneg : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hmR : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hm_succ
      have hA0_nonneg : 0 ≤ A0 := by
        dsimp [A0]
        have hF1 : (0 : ℝ) ≤ (F.card : ℝ) + 1 := by positivity
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hκnonneg) (sq_nonneg _)) hF1
      have hB0_nonneg : 0 ≤ B0 := by
        dsimp [B0]
        exact mul_nonneg (add_nonneg hFnonneg hm_nonneg) hκnonneg
      have hAB : A0 + B0 ≤ T0 := by
        dsimp [A0, B0, T0]
        have hinner : 2 * (m : ℝ) ^ 2 * ((F.card : ℝ) + 1) +
            ((F.card : ℝ) + (m : ℝ)) ≤
            2 * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1) := by
          have hdiff : 2 * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1) -
              (2 * (m : ℝ) ^ 2 * ((F.card : ℝ) + 1) +
                ((F.card : ℝ) + (m : ℝ))) =
              (4 * (m : ℝ) + 1) * (F.card : ℝ) + 3 * (m : ℝ) + 2 := by
            rw [← hmR]
            ring
          have hprod_nonneg : 0 ≤ (4 * (m : ℝ) + 1) * (F.card : ℝ) := by
            refine mul_nonneg ?_ hFnonneg
            nlinarith [hm_nonneg]
          have hdiff_nonneg : 0 ≤
              (4 * (m : ℝ) + 1) * (F.card : ℝ) + 3 * (m : ℝ) + 2 := by
            nlinarith [hprod_nonneg, hm_nonneg]
          linarith
        calc
          2 * (κ : ℝ) * (m : ℝ) ^ 2 * ((F.card : ℝ) + 1) +
              ((F.card : ℝ) + (m : ℝ)) * (κ : ℝ)
              = (κ : ℝ) * (2 * (m : ℝ) ^ 2 * ((F.card : ℝ) + 1) +
                  ((F.card : ℝ) + (m : ℝ))) := by ring
          _ ≤ (κ : ℝ) * (2 * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hinner hκnonneg
          _ = 2 * (κ : ℝ) * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1) := by ring
      have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn (B.edge_pos_of_nearRegular hNr hn)
      have hprod := pos_product_ge (A := A0) (B := B0) (T := T0)
        hA0_nonneg hB0_nonneg hAB hdpos
      have hfinal : 1 - 2 * (κ : ℝ) * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1) /
            B.avgDegree ≤ μ.prob G := by
        calc
          1 - 2 * (κ : ℝ) * (n : ℝ) ^ 2 * ((F.card : ℝ) + 1) / B.avgDegree =
              1 - T0 / B.avgDegree := by rfl
          _ ≤ max 0 (1 - A0 / B.avgDegree) * max 0 (1 - B0 / B.avgDegree) := hprod
          _ = max 0 (1 - B0 / B.avgDegree) * max 0 (1 - A0 / B.avgDegree) := by ring
          _ ≤ μ.prob G := hprob_ge
      simpa [μ, G] using hfinal

lemma treeHomLaw_injective_avoid_eq_good (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (F : Finset V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter (fun f : W → V =>
          Function.Injective f ∧ ∀ w : W, f w ∉ F)) =
      (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter (fun f : W → V => IsGood H colH B F f)) := by
  classical
  let μ := treeHomLaw H hH colH hcolH B hpos hE
  let J : Finset (W → V) :=
    Finset.univ.filter (fun f : W → V => Function.Injective f ∧ ∀ w : W, f w ∉ F)
  let G : Finset (W → V) :=
    Finset.univ.filter (fun f : W → V => IsGood H colH B F f)
  have hsub : G ⊆ J := by
    intro f hf
    simp only [G, J, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨hf.2.1, hf.2.2⟩
  have hzero : μ.prob (J \ G) = 0 := by
    unfold FinProb.prob
    refine Finset.sum_eq_zero fun f hf => ?_
    have hfJ : f ∈ J := (Finset.mem_sdiff.mp hf).1
    have hfG : f ∉ G := (Finset.mem_sdiff.mp hf).2
    have hfJ' : Function.Injective f ∧ ∀ w : W, f w ∉ F := by
      simpa [J] using hfJ
    have hnotclass : ¬ IsClassHom H colH B f := by
      intro hc
      have hgood : IsGood H colH B F f := ⟨hc, hfJ'.1, hfJ'.2⟩
      exact hfG (by simpa [G] using hgood)
    rw [treeHomLaw_mass_eq_zero_of_not_class H hH colH hcolH B hpos hE hnotclass]
  have hUnion : G ∪ (J \ G) = J := by
    ext f
    constructor
    · intro hf
      rcases Finset.mem_union.mp hf with hG | hJG
      · exact hsub hG
      · exact (Finset.mem_sdiff.mp hJG).1
    · intro hfJ
      by_cases hfG : f ∈ G
      · exact Finset.mem_union_left _ hfG
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hfJ, hfG⟩)
  have hdisj : Disjoint G (J \ G) := by
    rw [Finset.disjoint_left]
    intro f hfG hfJG
    exact (Finset.mem_sdiff.mp hfJG).2 hfG
  have hprob : μ.prob J = μ.prob G + μ.prob (J \ G) := by
    have h := FinProb.prob_union_of_disjoint μ hdisj
    rw [hUnion] at h
    exact h
  change μ.prob J = μ.prob G
  calc
    μ.prob J = μ.prob G + μ.prob (J \ G) := hprob
    _ = μ.prob G := by rw [hzero, add_zero]

end LeafCondition
