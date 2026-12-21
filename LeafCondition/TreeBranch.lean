import LeafCondition.TreeSplit
import LeafCondition.ProbExtra
import Mathlib

/-!
# Splitting a tree at a vertex: conditional independence

We package the vertex split of `TreeSplit.lean` as an equivalence between maps
on the whole tree with a fixed value at the split vertex and pairs of maps on
the two branches with the same fixed value.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

abbrev Split1Vertex (v : W) (A : Finset W) : Type _ :=
  ↥(insert v (A : Set W))

abbrev Split2Vertex (A : Finset W) : Type _ :=
  ↥((Finset.univ \ A : Finset W) : Set W)

def splitV1 (v : W) (A : Finset W) : Split1Vertex v A :=
  ⟨v, by simp⟩

def splitV2 (v : W) (A : Finset W) (hvA : v ∉ A) : Split2Vertex A :=
  ⟨v, by simp [hvA]⟩

abbrev SplitP1 (v : W) (A : Finset W) (a : V) : Type _ :=
  {g1 : Split1Vertex v A → V // g1 (splitV1 v A) = a}

abbrev SplitP2 (v : W) (A : Finset W) (hvA : v ∉ A) (a : V) : Type _ :=
  {g2 : Split2Vertex A → V // g2 (splitV2 v A hvA) = a}

noncomputable def splitMerge (v : W) (A : Finset W) (hvA : v ∉ A)
    (g1 : Split1Vertex v A → V) (g2 : Split2Vertex A → V) : W → V :=
  fun w =>
    if hw : w ∈ insert v (A : Set W) then
      g1 ⟨w, hw⟩
    else
      g2 ⟨w, by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        intro hwA
        exact hw (Set.mem_insert_of_mem v hwA)⟩

noncomputable def splitEquiv (v : W) (A : Finset W) (hvA : v ∉ A) (a : V) :
    {f : W → V // f v = a} ≃
      {g1 : Split1Vertex v A → V // g1 (splitV1 v A) = a} ×
        {g2 : Split2Vertex A → V // g2 (splitV2 v A hvA) = a} where
  toFun f :=
    ⟨⟨fun x => f.1 x.1, by simpa [splitV1] using f.2⟩,
      ⟨fun x => f.1 x.1, by simpa [splitV2] using f.2⟩⟩
  invFun p :=
    ⟨splitMerge v A hvA p.1.1 p.2.1, by
      have hmem : v ∈ insert v (A : Set W) := by simp
      rw [splitMerge, dif_pos hmem]
      have harg : (⟨v, hmem⟩ : Split1Vertex v A) = splitV1 v A := Subtype.ext rfl
      rw [harg]
      exact p.1.2⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    by_cases hw : w ∈ insert v (A : Set W)
    · simp [splitMerge, hw]
    · have hw2 : w ∈ ((Finset.univ \ A : Finset W) : Set W) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        intro hwA
        exact hw (Set.mem_insert_of_mem v hwA)
      simp [splitMerge, hw, hw2]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    rcases p1 with ⟨g1, hg1⟩
    rcases p2 with ⟨g2, hg2⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      have hx : x.1 ∈ insert v (A : Set W) := x.2
      simp [splitMerge, hx]
    · apply Subtype.ext
      funext x
      by_cases hx : x.1 ∈ insert v (A : Set W)
      · have hxmem : x.1 ∈ (Finset.univ \ A : Finset W) := by
          simpa using x.2
        have hxA : x.1 ∉ A := (Finset.mem_sdiff.mp hxmem).2
        have hxval : x.1 = v := by
          rcases Set.mem_insert_iff.mp hx with h | h
          · exact h
          · exact (hxA h).elim
        have hxeq : x = splitV2 v A hvA := Subtype.ext hxval
        rw [hxeq]
        simp only [splitV2]
        have hmem : v ∈ insert v (A : Set W) := by simp
        rw [splitMerge, dif_pos hmem]
        have harg : (⟨v, hmem⟩ : Split1Vertex v A) = splitV1 v A := Subtype.ext rfl
        rw [harg, hg1]
        trans g2 (splitV2 v A hvA)
        · exact hg2.symm
        · congr 1
      · simp [splitMerge, hx]

theorem treeHomLaw_split_weighted_sum
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (v : W) (A : Finset W) (hvA : v ∉ A)
    (hH1 : (H.induce (insert v A : Set W)).IsTree)
    (hH2 : (H.induce (↑(Finset.univ \ A) : Set W)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    (a : V) (S1 : Finset (Split1Vertex v A → V))
    (w : (Split2Vertex A → V) → ℝ) :
    (∑ f : W → V, if f v = a ∧ (fun x : Split1Vertex v A => f x.1) ∈ S1
        then (treeHomLaw H hH colH hcolH B hpos hE).mass f *
          w (fun x : Split2Vertex A => f x.1)
        else 0) =
      (ecard B.G : ℝ) / (deg B.G a : ℝ) *
        (∑ g1 : Split1Vertex v A → V,
          if g1 (splitV1 v A) = a ∧ g1 ∈ S1 then
            (treeHomLaw (H.induce (insert v A : Set W)) hH1
              (fun x : Split1Vertex v A => colH x.1)
              (by intro x y hxy; exact hcolH hxy) B hpos hE).mass g1
          else 0) *
        (∑ g2 : Split2Vertex A → V,
          if g2 (splitV2 v A hvA) = a then
            (treeHomLaw (H.induce (↑(Finset.univ \ A) : Set W)) hH2
              (fun x : Split2Vertex A => colH x.1)
              (by intro x y hxy; exact hcolH hxy) B hpos hE).mass g2 * w g2
          else 0) := by
  classical
  let μ : FinProb (W → V) := treeHomLaw H hH colH hcolH B hpos hE
  let μ1 : FinProb (Split1Vertex v A → V) :=
    treeHomLaw (H.induce (insert v A : Set W)) hH1
      (fun x : Split1Vertex v A => colH x.1) (by intro x y hxy; exact hcolH hxy) B hpos hE
  let μ2 : FinProb (Split2Vertex A → V) :=
    treeHomLaw (H.induce (↑(Finset.univ \ A) : Set W)) hH2
      (fun x : Split2Vertex A => colH x.1) (by intro x y hxy; exact hcolH hxy) B hpos hE
  let r1 : (W → V) → (Split1Vertex v A → V) := fun f x => f x.1
  let r2 : (W → V) → (Split2Vertex A → V) := fun f x => f x.1
  let L : (W → V) → ℝ := fun f =>
    if f v = a ∧ r1 f ∈ S1 then μ.mass f * w (r2 f) else 0
  change (∑ f : W → V, L f) =
    ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
      (∑ g1 : Split1Vertex v A → V,
        if g1 (splitV1 v A) = a ∧ g1 ∈ S1 then μ1.mass g1 else 0) *
      (∑ g2 : Split2Vertex A → V,
        if g2 (splitV2 v A hvA) = a then μ2.mass g2 * w g2 else 0)
  let e := splitEquiv v A hvA a
  have hLsub : (∑ f : W → V, L f) =
      ∑ f : {f : W → V // f v = a}, L f.1 := by
    have hfilter : (∑ f : W → V, L f) =
        ∑ f ∈ Finset.univ.filter (fun f : W → V => f v = a), L f := by
      have hconv : (∑ f : W → V, L f) =
          ∑ f : W → V, if f v = a then L f else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : f v = a <;> simp [L, hf]
      rw [hconv, Finset.sum_filter]
    rw [hfilter]
    exact Finset.sum_subtype (s := Finset.univ.filter (fun f : W → V => f v = a))
      (by intro x; simp) (fun f => L f)
  have hsum_e : (∑ f : {f : W → V // f v = a}, L f.1) =
      ∑ p : {g1 : Split1Vertex v A → V // g1 (splitV1 v A) = a} ×
             {g2 : Split2Vertex A → V // g2 (splitV2 v A hvA) = a},
        L (e.symm p).1 := by
    refine Fintype.sum_equiv e (fun f => L f.1) (fun p => L (e.symm p).1) ?_
    intro f
    rw [e.symm_apply_apply]
  have hdeg : (deg B.G a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hpos a))
  have he : (ecard B.G : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hE)
  have hsum1 : (∑ g1 : Split1Vertex v A → V,
        if g1 (splitV1 v A) = a ∧ g1 ∈ S1 then μ1.mass g1 else 0) =
      ∑ p1 : SplitP1 v A a, if p1.1 ∈ S1 then μ1.mass p1.1 else 0 := by
    have hfilter : (∑ g1 : Split1Vertex v A → V,
          if g1 (splitV1 v A) = a ∧ g1 ∈ S1 then μ1.mass g1 else 0) =
        ∑ g1 ∈ Finset.univ.filter (fun g1 : Split1Vertex v A → V =>
          g1 (splitV1 v A) = a ∧ g1 ∈ S1), μ1.mass g1 := by
      rw [← Finset.sum_filter]
    rw [hfilter]
    have hsplit : (∑ g1 ∈ Finset.univ.filter (fun g1 : Split1Vertex v A → V =>
          g1 (splitV1 v A) = a ∧ g1 ∈ S1), μ1.mass g1) =
        ∑ g1 ∈ Finset.univ.filter (fun g1 : Split1Vertex v A → V =>
          g1 (splitV1 v A) = a),
          (if g1 ∈ S1 then μ1.mass g1 else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g1 _ => ?_
      by_cases h : g1 ∈ S1
      · by_cases h2 : g1 (splitV1 v A) = a <;> simp [h, h2]
      · simp [h]
    rw [hsplit]
    exact Finset.sum_subtype (s := Finset.univ.filter (fun g1 : Split1Vertex v A → V =>
        g1 (splitV1 v A) = a)) (by intro x; simp) (fun g1 => if g1 ∈ S1 then μ1.mass g1 else 0)
  have hsum2 : (∑ g2 : Split2Vertex A → V,
        if g2 (splitV2 v A hvA) = a then μ2.mass g2 * w g2 else 0) =
      ∑ p2 : SplitP2 v A hvA a, μ2.mass p2.1 * w p2.1 := by
    have hfilter : (∑ g2 : Split2Vertex A → V,
          if g2 (splitV2 v A hvA) = a then μ2.mass g2 * w g2 else 0) =
        ∑ g2 ∈ Finset.univ.filter (fun g2 : Split2Vertex A → V =>
          g2 (splitV2 v A hvA) = a), μ2.mass g2 * w g2 := by
      rw [← Finset.sum_filter]
    rw [hfilter]
    exact Finset.sum_subtype (s := Finset.univ.filter (fun g2 : Split2Vertex A → V =>
        g2 (splitV2 v A hvA) = a)) (by intro x; simp) (fun g2 => μ2.mass g2 * w g2)
  have hG : ∀ (p1 : SplitP1 v A a) (p2 : SplitP2 v A hvA a),
      L (e.symm (p1, p2)).1 =
        ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
          (if p1.1 ∈ S1 then μ1.mass p1.1 else 0) *
          (μ2.mass p2.1 * w p2.1) := by
    intro p1 p2
    let f : W → V := (e.symm (p1, p2)).1
    have hf_v : f v = a := (e.symm (p1, p2)).2
    have h := e.apply_symm_apply (p1, p2)
    have hr1 : r1 f = p1.1 := by
      exact congrArg (fun q : SplitP1 v A a × SplitP2 v A hvA a => q.1.1) h
    have hr2 : r2 f = p2.1 := by
      exact congrArg (fun q : SplitP1 v A a × SplitP2 v A hvA a => q.2.1) h
    have hr1' : (fun x : Split1Vertex v A => f x.1) = p1.1 := by
      simpa [r1] using hr1
    have hr2' : (fun x : Split2Vertex A => f x.1) = p2.1 := by
      simpa [r2] using hr2
    have hLf : L f = if p1.1 ∈ S1 then μ.mass f * w p2.1 else 0 := by
      simp [L, r1, f, hf_v, hr1, hr2]
    have hsplit := treeHomLaw_split H hH colH hcolH B hpos hE v A hvA hH1 hH2 hnoCross f a hf_v
    have hsplit1 := hsplit
    rw [hr1', hr2'] at hsplit1
    have hsplit' : μ.mass f =
        μ1.mass p1.1 * μ2.mass p2.1 / ((deg B.G a : ℝ) / (ecard B.G : ℝ)) := by
      simpa [μ, μ1, μ2] using hsplit1
    have hsplit'' : μ.mass f =
        μ1.mass p1.1 * μ2.mass p2.1 * ((ecard B.G : ℝ) / (deg B.G a : ℝ)) := by
      rw [hsplit']
      field_simp [hdeg, he]
    calc
      L (e.symm (p1, p2)).1 = if p1.1 ∈ S1 then μ.mass f * w p2.1 else 0 := hLf
      _ = if p1.1 ∈ S1 then
            (μ1.mass p1.1 * μ2.mass p2.1 * ((ecard B.G : ℝ) / (deg B.G a : ℝ))) *
              w p2.1 else 0 := by rw [hsplit'']
      _ = ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
            (if p1.1 ∈ S1 then μ1.mass p1.1 else 0) *
            (μ2.mass p2.1 * w p2.1) := by
          by_cases hs : p1.1 ∈ S1
          · simp [hs]
            ring
          · simp [hs]
  rw [hLsub, hsum_e, Fintype.sum_prod_type]
  simp_rw [hG]
  have hfactor1 : (∑ p1 : SplitP1 v A a,
        ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
          (if p1.1 ∈ S1 then μ1.mass p1.1 else 0)) =
      ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
        (∑ p1 : SplitP1 v A a, if p1.1 ∈ S1 then μ1.mass p1.1 else 0) := by
    rw [Finset.mul_sum]
  calc
    (∑ p1 : SplitP1 v A a, ∑ p2 : SplitP2 v A hvA a,
        ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
          (if p1.1 ∈ S1 then μ1.mass p1.1 else 0) *
          (μ2.mass p2.1 * w p2.1))
        = ∑ p1 : SplitP1 v A a,
            (((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
              (if p1.1 ∈ S1 then μ1.mass p1.1 else 0)) *
            (∑ p2 : SplitP2 v A hvA a, μ2.mass p2.1 * w p2.1) := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.mul_sum]
    _ = (∑ p1 : SplitP1 v A a,
            ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
              (if p1.1 ∈ S1 then μ1.mass p1.1 else 0)) *
          (∑ p2 : SplitP2 v A hvA a, μ2.mass p2.1 * w p2.1) := by
          rw [Finset.sum_mul]
    _ = ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
          (∑ p1 : SplitP1 v A a, if p1.1 ∈ S1 then μ1.mass p1.1 else 0) *
          (∑ p2 : SplitP2 v A hvA a, μ2.mass p2.1 * w p2.1) := by
          rw [hfactor1]
    _ = ((ecard B.G : ℝ) / (deg B.G a : ℝ)) *
          (∑ g1 : Split1Vertex v A → V,
            if g1 (splitV1 v A) = a ∧ g1 ∈ S1 then μ1.mass g1 else 0) *
          (∑ g2 : Split2Vertex A → V,
            if g2 (splitV2 v A hvA) = a then μ2.mass g2 * w g2 else 0) := by
          rw [← hsum1, ← hsum2]

end LeafCondition
