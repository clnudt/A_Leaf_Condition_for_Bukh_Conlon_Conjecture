import LeafCondition.TreeRestrict
import LeafCondition.TreeSubtreeAtom
import LeafCondition.HostBounds
import LeafCondition.HostStep
import LeafCondition.ProbExtra
import Mathlib

/-!
# Injectivity bounds for random tree homomorphisms

We first record the exact conditional mass of a leaf extension, then prove the
injectivity/avoidance bound of Lemma 2.4(vi).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- Extending a map by a leaf image: the unnormalised mass is either zero or the
old mass divided by the degree of the parent image. -/
lemma treeHomMass_extendLeaf_eq (H : SimpleGraph W) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) {l p : W}
    (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (hdeg_l : deg H l = 1) (h : ↥({l}ᶜ : Set W) → V) (b : V) :
    treeHomMass H colH B (extendLeafFun l h b) =
      if B.G.Adj b (h ⟨p, by simpa using hp_adj.ne.symm⟩) then
        treeHomMass (H.induce ({l}ᶜ : Set W))
          (fun x : ↥({l}ᶜ : Set W) => colH x.1) B h /
          (deg B.G (h ⟨p, by simpa using hp_adj.ne.symm⟩) : ℝ)
      else 0 := by
  classical
  let H' : SimpleGraph ↥({l}ᶜ : Set W) := H.induce ({l}ᶜ : Set W)
  let colH' : ↥({l}ᶜ : Set W) → Bool := fun x => colH x.1
  let p' : ↥({l}ᶜ : Set W) := ⟨p, by simpa using hp_adj.ne.symm⟩
  change treeHomMass H colH B (extendLeafFun l h b) =
    if B.G.Adj b (h p') then
      treeHomMass H' colH' B h / (deg B.G (h p') : ℝ) else 0
  by_cases hC : IsClassHom H' colH' B h
  · have hcond : IsClassHom H colH B (extendLeafFun l h b) ↔ B.G.Adj b (h p') := by
      rw [isClassHom_extend_iff H colH hcolH B hp_adj hp_unique h b]
      constructor
      · rintro ⟨_, hadj⟩
        exact hadj
      · intro hadj
        exact ⟨hC, hadj⟩
    have hgp : extendLeafFun l h b p = h p' := by
      simp [extendLeafFun, p', hp_adj.ne.symm]
    have hext : (fun w : ↥({l}ᶜ : Set W) => extendLeafFun l h b w.1) = h := by
      funext w
      simp [extendLeafFun, leafVertex_ne w]
    have hppos : 0 < deg B.G (extendLeafFun l h b p) := by
      rw [hgp]
      exact hpos (h p')
    have hw := rawWeight_leaf_eq H B hdeg_l hp_adj hp_unique
      (extendLeafFun l h b) hppos
    have hraw : rawWeight H B (extendLeafFun l h b) =
        rawWeight H' B h / (deg B.G (h p') : ℝ) := by
      rw [hw, hext, hgp]
    have ht : treeHomMass H' colH' B h = rawWeight H' B h := by
      simp [treeHomMass, hC]
    by_cases hadj : B.G.Adj b (h p')
    · have hc : IsClassHom H colH B (extendLeafFun l h b) := hcond.mpr hadj
      simp [treeHomMass, hc, hraw, hadj, hC, ht]
    ·
      have hc : ¬ IsClassHom H colH B (extendLeafFun l h b) := by
        intro hh
        exact hadj (hcond.mp hh)
      simp [treeHomMass, hc, hadj]
  · have hl : ¬ IsClassHom H colH B (extendLeafFun l h b) := by
      intro hh
      exact hC ((isClassHom_extend_iff H colH hcolH B hp_adj hp_unique h b).mp hh).1
    have ht : treeHomMass H' colH' B h = 0 := by
      unfold treeHomMass
      rw [if_neg hC]
    have hl0 : treeHomMass H colH B (extendLeafFun l h b) = 0 := by
      unfold treeHomMass
      rw [if_neg hl]
    rw [hl0, ht]
    by_cases hadj : B.G.Adj b (h p')
    · simp [hadj]
    · simp [hadj]

/-- The normalised conditional mass of a leaf extension. -/
lemma treeHomLaw_extendLeaf_mass (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {l p : W} (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (hdeg_l : deg H l = 1)
    (hH' : (H.induce ({l}ᶜ : Set W)).IsTree) (h : ↥({l}ᶜ : Set W) → V)
    (b : V) :
    (treeHomLaw H hH colH hcolH B hpos hE).mass (extendLeafFun l h b) =
      (treeHomLaw (H.induce ({l}ᶜ : Set W)) hH'
          (fun x : ↥({l}ᶜ : Set W) => colH x.1)
          (by intro x y hxy; exact hcolH hxy) B hpos hE).mass h *
        (if B.G.Adj b (h ⟨p, by simpa using hp_adj.ne.symm⟩) then
          1 / (deg B.G (h ⟨p, by simpa using hp_adj.ne.symm⟩) : ℝ) else 0) := by
  classical
  let H' : SimpleGraph ↥({l}ᶜ : Set W) := H.induce ({l}ᶜ : Set W)
  let colH' : ↥({l}ᶜ : Set W) → Bool := fun x => colH x.1
  have hm := treeHomMass_extendLeaf_eq H colH hcolH B hpos hp_adj hp_unique hdeg_l h b
  have he : (ecard B.G : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hE)
  have hd : (deg B.G (h ⟨p, by simpa using hp_adj.ne.symm⟩) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hpos _))
  change treeHomMass H colH B (extendLeafFun l h b) / (ecard B.G : ℝ) =
    (treeHomMass H' colH' B h / (ecard B.G : ℝ)) *
      (if B.G.Adj b (h ⟨p, by simpa using hp_adj.ne.symm⟩) then
        1 / (deg B.G (h ⟨p, by simpa using hp_adj.ne.symm⟩) : ℝ) else 0)
  rw [hm]
  by_cases hadj : B.G.Adj b (h ⟨p, by simpa using hp_adj.ne.symm⟩)
  · simp only [if_pos hadj]
    field_simp [he, hd]
    rfl
  · simp [hadj]

/-- A class-preserving injective map avoiding `F`. -/
def IsGood (H : SimpleGraph W) (colH : W → Bool) (B : BipartiteHost V) (F : Finset V)
    (f : W → V) : Prop :=
  IsClassHom H colH B f ∧ Function.Injective f ∧ ∀ w : W, f w ∉ F

/-- Extending an injective map by a leaf stays injective iff the new value is
outside the range. -/
lemma injective_extendLeaf_iff (h : ↥({l}ᶜ : Set W) → V)
    (hh : Function.Injective h) (b : V) :
    Function.Injective (extendLeafFun l h b) ↔ b ∉ Set.range h := by
  classical
  constructor
  · intro hinj hb
    rcases hb with ⟨x, hx⟩
    have h1 : extendLeafFun l h b l = b := by simp [extendLeafFun]
    have hxl : x.1 ≠ l := by
      intro h
      apply x.2
      rw [Set.mem_singleton_iff]
      exact h
    have h2 : extendLeafFun l h b x.1 = h x := by
      simp [extendLeafFun, hxl]
    have h3 : extendLeafFun l h b l = extendLeafFun l h b x.1 := by
      rw [h1, h2, hx]
    have hlx : l = x.1 := hinj h3
    have hmem : x.1 ∈ ({l} : Set W) := by
      rw [Set.mem_singleton_iff]
      exact hlx.symm
    exact x.2 hmem
  · intro hb u v huv
    by_cases hu : u = l
    · subst u
      by_cases hv : v = l
      · subst v
        rfl
      · have h1 : extendLeafFun l h b l = b := by simp [extendLeafFun]
        have h2 : extendLeafFun l h b v = h ⟨v, by simpa using hv⟩ := by
          simp [extendLeafFun, hv]
        rw [h1, h2] at huv
        exact (hb ⟨⟨v, by simpa using hv⟩, huv.symm⟩).elim
    · by_cases hv : v = l
      · subst v
        have h1 : extendLeafFun l h b l = b := by simp [extendLeafFun]
        have h2 : extendLeafFun l h b u = h ⟨u, by simpa using hu⟩ := by
          simp [extendLeafFun, hu]
        rw [h1, h2] at huv
        exact (hb ⟨⟨u, by simpa using hu⟩, huv⟩).elim
      · have hu' : u ∈ ({l}ᶜ : Set W) := by simpa using hu
        have hv' : v ∈ ({l}ᶜ : Set W) := by simpa using hv
        have huv' : h ⟨u, hu'⟩ = h ⟨v, hv'⟩ := by
          simpa [extendLeafFun, hu, hv] using huv
        exact congrArg Subtype.val (hh huv')

/-- Conditional success probability of extending a good map by a leaf. -/
lemma sum_good_extend_ge (H : SimpleGraph W) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v)
    {l p : W} (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (hdeg_l : deg H l = 1) {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (F : Finset V) (h : ↥({l}ᶜ : Set W) → V)
    (hgood : IsGood (H.induce ({l}ᶜ : Set W))
      (fun x : ↥({l}ᶜ : Set W) => colH x.1) B F h)
    (a : V) (ha : a = h ⟨p, by simpa using hp_adj.ne.symm⟩) :
    (∑ b : V, if IsGood H colH B F (extendLeafFun l h b) then
        (if B.G.Adj b a then 1 / (deg B.G a : ℝ) else 0) else 0) ≥
      1 - ((F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ)) * κ /
        B.avgDegree := by
  classical
  let U : Finset V := F ∪ Finset.univ.image h
  let c : ℝ := 1 / (deg B.G a : ℝ)
  let w : V → ℝ := fun b => if B.G.Adj b a then c else 0
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn (B.edge_pos_of_nearRegular hNr hn)
  have hinj_h : Function.Injective h := hgood.2.1
  have havoid_h : ∀ x : ↥({l}ᶜ : Set W), h x ∉ F := hgood.2.2
  have hclass_ext : ∀ b : V,
      IsClassHom H colH B (extendLeafFun l h b) ↔
        B.G.Adj b (h ⟨p, by simpa using hp_adj.ne.symm⟩) := by
    intro b
    rw [isClassHom_extend_iff H colH hcolH B hp_adj hp_unique h b]
    exact ⟨fun hh => hh.2, fun hadj => ⟨hgood.1, hadj⟩⟩
  have hclass_a : ∀ b : V,
      IsClassHom H colH B (extendLeafFun l h b) ↔ B.G.Adj b a := by
    intro b
    simpa [ha] using hclass_ext b
  have hgood_iff : ∀ b : V,
      IsGood H colH B F (extendLeafFun l h b) ↔
        b ∉ U ∧ B.G.Adj b a := by
    intro b
    constructor
    · intro hg
      refine ⟨?_, (hclass_a b).mp hg.1⟩
      have hbF : b ∉ F := by
        intro hbF
        have hbl : extendLeafFun l h b l = b := by simp [extendLeafFun]
        have hmem : extendLeafFun l h b l ∈ F := by rwa [hbl]
        exact hg.2.2 l hmem
      have hbrange : b ∉ Set.range h :=
        (injective_extendLeaf_iff h hinj_h b).mp hg.2.1
      intro hmem
      simp only [U, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with hbF' | ⟨x, -, hx⟩
      · exact hbF hbF'
      · exact hbrange ⟨x, hx⟩
    · rintro ⟨hbU, hadj⟩
      have hbF : b ∉ F := by
        intro hbF
        exact hbU (by simp [U, hbF])
      have hbrange : b ∉ Set.range h := by
        rintro ⟨x, hx⟩
        have hbim : b ∈ Finset.univ.image h :=
          Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
        exact hbU (by
          simp only [U, Finset.mem_union]
          exact Or.inr hbim)
      refine ⟨(hclass_a b).mpr hadj,
        (injective_extendLeaf_iff h hinj_h b).mpr hbrange, ?_⟩
      intro x
      by_cases hx : x = l
      · subst x
        have hxl : extendLeafFun l h b l = b := by simp [extendLeafFun]
        rw [hxl]
        exact hbF
      · have hxh : extendLeafFun l h b x = h ⟨x, by simpa using hx⟩ := by
          simp [extendLeafFun, hx]
        rw [hxh]
        exact havoid_h ⟨x, by simpa using hx⟩
  have hsum_eq :
      (∑ b : V, if IsGood H colH B F (extendLeafFun l h b) then w b else 0) =
        ∑ b : V, if b ∉ U then w b else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∉ U
    · by_cases hadj : B.G.Adj b a
      · have hg : IsGood H colH B F (extendLeafFun l h b) :=
          (hgood_iff b).mpr ⟨hb, hadj⟩
        simp [w, hb, hadj, hg, c]
      · have hnot : ¬ IsGood H colH B F (extendLeafFun l h b) :=
          fun hh => hadj ((hgood_iff b).mp hh).2
        simp [w, hb, hadj, hnot]
    · have hnot : ¬ IsGood H colH B F (extendLeafFun l h b) :=
        fun hh => hb ((hgood_iff b).mp hh).1
      simp [w, hb, hnot]
  have hw_eq : ∀ b : V, w b = (hostStep B hpos a).mass b := by
    intro b
    by_cases hab : B.G.Adj b a
    · have hab' : B.G.Adj a b := hab.symm
      simp [w, c, hostStep_apply, hab, hab']
    · have hnot' : ¬ B.G.Adj a b := fun h => hab h.symm
      simp [w, hostStep_apply, hab, hnot']
  have hsum_all : (∑ b : V, w b) = 1 := by
    simp_rw [hw_eq]
    exact (hostStep B hpos a).sum_mass
  have hU_bound : (∑ b ∈ U, w b) ≤ (U.card : ℝ) * (κ / B.avgDegree) := by
    have hprob : (hostStep B hpos a).prob U ≤
        (U.card : ℝ) * (κ / B.avgDegree) := by
      refine FinProb.prob_le_card_mul (hostStep B hpos a) U ?_
      intro b _
      exact hostStep_mass_le B hpos hNr hn a b
    simpa [FinProb.prob, hw_eq] using hprob
  have hUcard : (U.card : ℝ) ≤
      (F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ) := by
    have h1 : U.card ≤ F.card + (Finset.univ.image h).card :=
      Finset.card_union_le F (Finset.univ.image h)
    have h2 : (Finset.univ.image h).card ≤ Fintype.card ↥({l}ᶜ : Set W) := by
      simpa using (Finset.card_image_le
        (s := (Finset.univ : Finset ↥({l}ᶜ : Set W))) (f := h))
    have h3 : U.card ≤ F.card + Fintype.card ↥({l}ᶜ : Set W) := by
      omega
    exact_mod_cast h3
  have hcard_κ : (U.card : ℝ) * (κ / B.avgDegree) ≤
      ((F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ)) * κ / B.avgDegree := by
    have hκd : 0 ≤ κ / B.avgDegree :=
      div_nonneg (le_of_lt hNr.1) (le_of_lt hdpos)
    calc
      (U.card : ℝ) * (κ / B.avgDegree) ≤
          ((F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ)) *
            (κ / B.avgDegree) :=
        mul_le_mul_of_nonneg_right hUcard hκd
      _ = ((F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ)) * κ /
            B.avgDegree := by ring
  have hsplit : (∑ b : V, if b ∉ U then w b else 0) =
      (∑ b : V, w b) - ∑ b ∈ U, w b := by
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter (fun b : V => b ∉ U)) = Finset.univ \ U := by
      ext b
      simp
    rw [hset]
    have h := Finset.sum_sdiff (Finset.subset_univ U) (f := w)
    linarith
  change (∑ b : V,
      if IsGood H colH B F (extendLeafFun l h b) then w b else 0) ≥
    1 - ((F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ)) * κ /
      B.avgDegree
  calc
    (∑ b : V, if IsGood H colH B F (extendLeafFun l h b) then w b else 0)
        = ∑ b : V, if b ∉ U then w b else 0 := hsum_eq
    _ = (∑ b : V, w b) - ∑ b ∈ U, w b := hsplit
    _ = 1 - ∑ b ∈ U, w b := by rw [hsum_all]
    _ ≥ 1 - (U.card : ℝ) * (κ / B.avgDegree) := by linarith [hU_bound]
    _ ≥ 1 - ((F.card : ℝ) + (Fintype.card ↥({l}ᶜ : Set W) : ℝ)) *
          κ / B.avgDegree := by linarith [hcard_κ]

lemma treeHomLaw_mass_eq_zero_of_not_class (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {f : W → V} (hf : ¬ IsClassHom H colH B f) :
    (treeHomLaw H hH colH hcolH B hpos hE).mass f = 0 := by
  unfold treeHomLaw treeHomMass
  simp [hf]

lemma injective_of_card_eq_one (hcard1 : Fintype.card W = 1) (f : W → V) :
    Function.Injective f := by
  haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  intro x y _
  exact Subsingleton.elim x y

/-- Simple algebra for the induction step: a product of two lower bounds,
clipped at zero, still dominates the target bound. -/
lemma pos_product_ge {A B T d : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hAB : A + B ≤ T) (hd : 0 < d) :
    1 - T / d ≤ max 0 (1 - A / d) * max 0 (1 - B / d) := by
  by_cases hA : 0 ≤ 1 - A / d
  · by_cases hB : 0 ≤ 1 - B / d
    · rw [max_eq_right hA, max_eq_right hB]
      have hT : 1 - T / d ≤ 1 - (A + B) / d := by
        have := div_le_div_of_nonneg_right hAB (le_of_lt hd)
        linarith
      have hEq : (1 - A / d) * (1 - B / d) =
          1 - (A + B) / d + A * B / (d * d) := by
        field_simp [ne_of_gt hd]
        ring
      have hmul : 0 ≤ A * B / (d * d) := by positivity
      rw [hEq]
      linarith
    · have hBneg : 1 - B / d < 0 := by linarith
      have hmaxB : max 0 (1 - B / d) = 0 := max_eq_left (le_of_lt hBneg)
      rw [hmaxB, mul_zero]
      have hBd : 1 < B / d := by linarith
      have hBT : B ≤ T := by linarith [hA0]
      have hTd : B / d ≤ T / d := div_le_div_of_nonneg_right hBT (le_of_lt hd)
      linarith
  · have hAneg : 1 - A / d < 0 := by linarith
    have hmaxA : max 0 (1 - A / d) = 0 := max_eq_left (le_of_lt hAneg)
    rw [hmaxA, zero_mul]
    have hAd : 1 < A / d := by linarith
    have hAT : A ≤ T := by linarith [hB0]
    have hTd : A / d ≤ T / d := div_le_div_of_nonneg_right hAT (le_of_lt hd)
    linarith

/-- Base case `n = 1` of the injectivity/avoidance bound. -/
lemma treeHomLaw_good_prob_one (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (hcard1 : Fintype.card W = 1) (F : Finset V) :
    1 - 2 * (κ : ℝ) * (1 : ℝ) ^ 2 * ((F.card : ℝ) + 1) / B.avgDegree ≤
      (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter (fun f : W → V => IsGood H colH B F f)) := by
  classical
  let μ := treeHomLaw H hH colH hcolH B hpos hE
  let G : Finset (W → V) :=
    Finset.univ.filter (fun f : W → V => IsGood H colH B F f)
  let Bad : Finset (W → V) := Finset.univ \ G
  let Bcls : Finset (W → V) :=
    Bad.filter (fun f : W → V => IsClassHom H colH B f)
  have hbadprob : μ.prob Bad = 1 - μ.prob G := by
    simpa [μ, Bad, G] using FinProb.prob_univ_sdiff μ G
  have hzero_rest : μ.prob (Bad \ Bcls) = 0 := by
    unfold FinProb.prob
    apply Finset.sum_eq_zero
    intro f hf
    have hfb : f ∈ Bad := (Finset.mem_sdiff.mp hf).1
    have hfnotBcls : f ∉ Bcls := (Finset.mem_sdiff.mp hf).2
    have hnotclass : ¬ IsClassHom H colH B f := by
      intro hc
      exact hfnotBcls (Finset.mem_filter.mpr ⟨hfb, hc⟩)
    rw [treeHomLaw_mass_eq_zero_of_not_class H hH colH hcolH B hpos hE hnotclass]
  have hsub : Bcls ⊆ Bad := by
    intro f hf
    exact (Finset.mem_filter.mp hf).1
  have hUnion : Bcls ∪ (Bad \ Bcls) = Bad := by
    ext f
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hf | ⟨hf, -⟩)
      · exact hsub hf
      · exact hf
    · intro hf
      by_cases hc : f ∈ Bcls
      · exact Or.inl hc
      · exact Or.inr ⟨hf, hc⟩
  have hdisj : Disjoint Bcls (Bad \ Bcls) := by
    rw [Finset.disjoint_left]
    intro f hfb hfd
    exact (Finset.mem_sdiff.mp hfd).2 hfb
  have hprobBadBcls : μ.prob Bad = μ.prob Bcls := by
    have h := FinProb.prob_union_of_disjoint μ hdisj
    rw [hUnion] at h
    rw [h, hzero_rest, add_zero]
  have hcardBcls : Bcls.card ≤ F.card := by
    obtain ⟨w0, hw0⟩ := Fintype.card_eq_one_iff.mp hcard1
    have hmaps : Set.MapsTo (fun f : W → V => f w0) (Bcls : Set (W → V))
        (F : Set V) := by
      intro f hf
      have hfb : f ∈ Bad := (Finset.mem_filter.mp hf).1
      have hclass : IsClassHom H colH B f := (Finset.mem_filter.mp hf).2
      have hfNotG : f ∉ G := (Finset.mem_sdiff.mp hfb).2
      have hnotGood : ¬ IsGood H colH B F f := by
        intro hg
        exact hfNotG (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hg⟩)
      have hinj := injective_of_card_eq_one hcard1 f
      have hnotavoid : ¬ ∀ w : W, f w ∉ F := by
        intro havoid
        exact hnotGood ⟨hclass, hinj, havoid⟩
      push_neg at hnotavoid
      rcases hnotavoid with ⟨w, hwF⟩
      have hw : w = w0 := hw0 w
      simpa [hw] using hwF
    have hinjOn : Set.InjOn (fun f : W → V => f w0) (Bcls : Set (W → V)) := by
      intro f _ g _ hfg
      funext w
      rw [hw0 w]
      exact hfg
    have h := Finset.card_le_card_of_injOn (fun f : W → V => f w0) hmaps hinjOn
    simpa using h
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn (B.edge_pos_of_nearRegular hNr hn)
  have hleft_n : 2 * κ / (B.n : ℝ) ≤ 2 * κ / B.avgDegree := by
    have hnpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
    have hd_le_n : B.avgDegree ≤ B.n := B.avgDegree_le_n hn
    have hrec : 1 / (B.n : ℝ) ≤ 1 / B.avgDegree :=
      one_div_le_one_div_of_le hdpos hd_le_n
    have htwo : 0 ≤ 2 * (κ : ℝ) := by nlinarith
    have := mul_le_mul_of_nonneg_left hrec htwo
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hbound : ∀ f ∈ Bcls, μ.mass f ≤ 2 * κ / B.avgDegree := by
    intro f _
    have h1 := treeHomLaw_mass_le_one H hH colH hcolH B hpos hE hNr hn hκ1 hcard1 f
    exact h1.trans hleft_n
  have hc_nonneg : 0 ≤ 2 * (κ : ℝ) / B.avgDegree :=
    div_nonneg (by nlinarith) (le_of_lt hdpos)
  have hcardR : (Bcls.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcardBcls
  have hprobBcls_le : μ.prob Bcls ≤ (F.card : ℝ) * (2 * κ / B.avgDegree) := by
    have h := FinProb.prob_le_card_mul μ Bcls hbound
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hc_nonneg)
  have hBad_le : μ.prob Bad ≤
      2 * (κ : ℝ) * ((F.card : ℝ) + 1) / B.avgDegree := by
    calc
      μ.prob Bad = μ.prob Bcls := hprobBadBcls
      _ ≤ (F.card : ℝ) * (2 * κ / B.avgDegree) := hprobBcls_le
      _ ≤ ((F.card : ℝ) + 1) * (2 * κ / B.avgDegree) := by
            have hFnonneg : 0 ≤ (F.card : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (by linarith) hc_nonneg
      _ = 2 * (κ : ℝ) * ((F.card : ℝ) + 1) / B.avgDegree := by ring
  have hgood_lower : 1 - 2 * (κ : ℝ) * ((F.card : ℝ) + 1) / B.avgDegree ≤
      μ.prob G := by
    have h := hbadprob
    have hb := hBad_le
    linarith
  have hG : μ.prob G = (treeHomLaw H hH colH hcolH B hpos hE).prob
      (Finset.univ.filter (fun f : W → V => IsGood H colH B F f)) := rfl
  simpa [one_pow] using hgood_lower

end LeafCondition
