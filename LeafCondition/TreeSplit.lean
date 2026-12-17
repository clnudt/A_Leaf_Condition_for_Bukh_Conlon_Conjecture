import LeafCondition.TreeLaw
import Mathlib

/-!
# Splitting the random tree-homomorphism law at a vertex

This file formalises the factorisation of the unnormalised tree-homomorphism
mass at a vertex split of a tree, together with the corresponding factorisation
of the normalised law.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-! ### Combinatorics of the split `S₁ = insert v A`, `S₂ = univ \\ A` -/

lemma mem_S1_or_mem_S2 (v : W) (A : Finset W) (w : W) :
    w ∈ insert v A ∨ w ∈ Finset.univ \ A := by
  by_cases hw : w ∈ A
  · exact Or.inl (Finset.mem_insert_of_mem hw)
  · exact Or.inr (by simp [hw])

lemma mem_inter_S1_S2 {v : W} {A : Finset W} (hvA : v ∉ A) {w : W} :
    w ∈ insert v A ∩ (Finset.univ \ A) ↔ w = v := by
  constructor
  · intro hw
    have h1 := (Finset.mem_inter.mp hw).1
    have h2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2
    rcases Finset.mem_insert.mp h1 with h | h
    · exact h
    · exact absurd h h2
  · intro hw
    rw [hw]
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_insert_self v A, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩⟩

lemma mem_S2_of_mem_compl_S1 {v : W} {A : Finset W} {w : W}
    (hw : w ∈ Finset.univ \ (insert v A : Finset W)) :
    w ∈ Finset.univ \ A := by
  rw [Finset.mem_sdiff] at hw ⊢
  exact ⟨Finset.mem_univ w, fun hwA => hw.2 (Finset.mem_insert_of_mem hwA)⟩

lemma ne_v_of_mem_compl_S1 {v : W} {A : Finset W} {w : W}
    (hw : w ∈ Finset.univ \ (insert v A : Finset W)) : w ≠ v := by
  intro hwv
  apply (Finset.mem_sdiff.mp hw).2
  rw [hwv]
  exact Finset.mem_insert_self v A

lemma S2_eq_insert_sdiff {v : W} {A : Finset W} (hvA : v ∉ A) :
    (Finset.univ \ A : Finset W) =
      insert v (Finset.univ \ (insert v A : Finset W)) := by
  ext w
  constructor
  · intro hw
    have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
    by_cases hwv : w = v
    · rw [hwv]
      exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · exact hwv h
          · exact hwA h⟩)
  · intro hw
    rcases Finset.mem_insert.mp hw with hEq | hw
    · rw [hEq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
    · exact mem_S2_of_mem_compl_S1 hw

/-! ### Degrees under the split -/

lemma deg_induce_eq_nbrsIn (H : SimpleGraph W) (S : Finset W) (T : Set W)
    [Fintype T] [DecidableEq T]
    (hST : ∀ x, x ∈ S ↔ x ∈ T) (a : W) (ha : a ∈ S) :
    deg (H.induce T) ⟨a, (hST a).mp ha⟩ = (nbrsIn H a S).card := by
  classical
  let v : T := ⟨a, (hST a).mp ha⟩
  change deg (H.induce T) v = (nbrsIn H a S).card
  symm
  unfold deg
  refine Finset.card_bij (s := nbrsIn H a S) (t := nbrs (H.induce T) v)
    (fun x hx => (⟨x, (hST x).mp (mem_nbrsIn.mp hx).2⟩ : T)) ?_ ?_ ?_
  · intro x hx
    rw [mem_nbrs]
    simpa [v] using (mem_nbrsIn.mp hx).1
  · intro x1 hx1 x2 hx2 h
    simpa using congrArg Subtype.val h
  · intro y hy
    refine ⟨y.1, ?_, ?_⟩
    · rw [mem_nbrsIn]
      constructor
      · have hadj : (H.induce T).Adj v y := mem_nbrs.mp hy
        simpa [v] using hadj
      · exact (hST y.1).mpr y.2
    · apply Subtype.ext
      rfl

lemma deg_induce_eq_of_neighborSet_subset (H : SimpleGraph W) (T : Set W)
    [Fintype T] [DecidableEq T] (a : W)
    (ha : a ∈ T) (hsub : H.neighborSet a ⊆ T) :
    deg (H.induce T) ⟨a, ha⟩ = deg H a := by
  classical
  symm
  unfold deg
  refine Finset.card_bij (s := nbrs H a) (t := nbrs (H.induce T) ⟨a, ha⟩)
    (fun x hx =>
      (⟨x, hsub ((SimpleGraph.mem_neighborSet H a x).mpr (mem_nbrs.mp hx))⟩ : T))
    ?_ ?_ ?_
  · intro x hx
    rw [mem_nbrs]
    simpa using (mem_nbrs.mp hx)
  · intro x1 hx1 x2 hx2 h
    exact congrArg Subtype.val h
  · intro y hy
    refine ⟨y.1, ?_, ?_⟩
    · rw [mem_nbrs]
      have hadj : (H.induce T).Adj ⟨a, ha⟩ y := mem_nbrs.mp hy
      simpa using hadj
    · apply Subtype.ext
      rfl

lemma deg_induce_S1_eq_of_mem_A
    (H : SimpleGraph W) (v : W) (A : Finset W)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    {a : W} (ha : a ∈ A) :
    deg (H.induce (insert v A : Set W)) ⟨a, by simp [ha]⟩ = deg H a := by
  classical
  have hsub : H.neighborSet a ⊆ (insert v A : Set W) := by
    intro x hx
    have hxadj : H.Adj a x := (SimpleGraph.mem_neighborSet H a x).mp hx
    by_contra hxS
    have hmem : x ∈ Finset.univ \ (insert v A : Finset W) := by
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, by simpa using hxS⟩
    exact hnoCross a ha x hmem hxadj
  exact deg_induce_eq_of_neighborSet_subset H (insert v A : Set W) a (by simp [ha]) hsub

lemma deg_induce_S2_eq_of_mem
    (H : SimpleGraph W) (v : W) (A : Finset W)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    {a : W} (ha : a ∈ Finset.univ \ A) (hav : a ≠ v) :
    deg (H.induce (↑(Finset.univ \ A) : Set W)) ⟨a, by simpa using ha⟩ = deg H a := by
  classical
  have hsub : H.neighborSet a ⊆ (↑(Finset.univ \ A) : Set W) := by
    intro x hx
    have hxadj : H.Adj a x := (SimpleGraph.mem_neighborSet H a x).mp hx
    have hxnotA : x ∉ A := by
      intro hxA
      have haNotS1 : a ∉ insert v A := by
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hav h
        · exact (Finset.mem_sdiff.mp ha).2 h
      have hxa : a ∈ Finset.univ \ (insert v A : Finset W) := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ a, haNotS1⟩
      exact hnoCross x hxA a hxa hxadj.symm
    simp [hxnotA]
  exact deg_induce_eq_of_neighborSet_subset H (↑(Finset.univ \ A) : Set W) a
    (by simpa using ha) hsub

lemma deg_split_at_v
    (H : SimpleGraph W) (v : W) (A : Finset W) (hvA : v ∉ A) :
    deg H v =
      deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ +
      deg (H.induce (↑(Finset.univ \ A) : Set W)) ⟨v, by simp [hvA]⟩ := by
  classical
  have hd1 : deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ =
      (nbrsIn H v (insert v A)).card :=
    deg_induce_eq_nbrsIn H (insert v A) (insert v A : Set W)
      (fun x => by simp) v (by simp)
  have hd2 : deg (H.induce (↑(Finset.univ \ A) : Set W)) ⟨v, by simp [hvA]⟩ =
      (nbrsIn H v (Finset.univ \ A)).card :=
    deg_induce_eq_nbrsIn H (Finset.univ \ A) (↑(Finset.univ \ A) : Set W)
      (fun x => by simp) v (by simp [hvA])
  rw [show deg H v = (nbrs H v).card from rfl, hd1, hd2]
  have hunion : nbrsIn H v (insert v A) ∪ nbrsIn H v (Finset.univ \ A) = nbrs H v := by
    ext x
    simp only [Finset.mem_union, mem_nbrsIn, mem_nbrs]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases mem_S1_or_mem_S2 v A x with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hdisj : Disjoint (nbrsIn H v (insert v A)) (nbrsIn H v (Finset.univ \ A)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' := mem_nbrsIn.mp hx1
    have hx2' := mem_nbrsIn.mp hx2
    have hxv : x = v := by
      have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hx2'.2).2
      rcases Finset.mem_insert.mp hx1'.2 with h | h
      · exact h
      · exact absurd h hxnotA
    rw [hxv] at hx1'
    exact H.loopless.irrefl (a := v) hx1'.1
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-! ### Product splitting -/

lemma rawWeight_split_cover
    (H : SimpleGraph W) (B : BipartiteHost V) (v : W) (A : Finset W) (hvA : v ∉ A)
    (f : W → V) :
    rawWeight H B f =
      (deg B.G (f v) : ℝ) ^ ((1 : ℤ) - (deg H v : ℤ)) *
        (∏ x ∈ A, (deg B.G (f x) : ℝ) ^ ((1 : ℤ) - (deg H x : ℤ))) *
        (∏ x ∈ Finset.univ \ (insert v A : Finset W),
          (deg B.G (f x) : ℝ) ^ ((1 : ℤ) - (deg H x : ℤ))) := by
  classical
  let F : W → ℝ := fun x => (deg B.G (f x) : ℝ) ^ ((1 : ℤ) - (deg H x : ℤ))
  change (∏ x : W, F x) = _
  have hU : (insert v A : Finset W) ∪ (Finset.univ \ (insert v A : Finset W))
      = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdisj : Disjoint (insert v A : Finset W)
      (Finset.univ \ (insert v A : Finset W)) := Finset.disjoint_sdiff
  conv_lhs => rw [← hU]
  rw [Finset.prod_union hdisj, Finset.prod_insert hvA]

lemma rawWeight_induce_S1
    (H : SimpleGraph W) (B : BipartiteHost V) (v : W) (A : Finset W) (hvA : v ∉ A)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    (f : W → V) :
    rawWeight (H.induce (insert v A : Set W)) B
        (fun x : ↥(insert v A : Set W) => f x.1) =
      (deg B.G (f v) : ℝ) ^
          ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ : ℤ)) *
        ∏ x ∈ A, (deg B.G (f x) : ℝ) ^ ((1 : ℤ) - (deg H x : ℤ)) := by
  classical
  let G : W → ℝ := fun x =>
    if hx : x ∈ (insert v A : Set W) then
      (deg B.G (f x) : ℝ) ^
        ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) ⟨x, hx⟩ : ℤ))
    else 1
  have hterm : (∏ x : ↥(insert v A : Set W),
        (deg B.G (f x.1) : ℝ) ^
          ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) x : ℤ)))
      = ∏ x : ↥(insert v A : Set W), G x.1 := by
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [G]
    rw [dif_pos x.2]
  have hsub : (∏ x ∈ insert v A, G x) =
      ∏ x : ↥(insert v A : Set W), G x.1 := by
    rw [Finset.prod_subtype (s := insert v A)
      (p := fun x => x ∈ (insert v A : Set W)) (h := fun x => by simp) (f := G)]
  unfold rawWeight
  rw [hterm, ← hsub, Finset.prod_insert hvA]
  have hGv : G v = (deg B.G (f v) : ℝ) ^
      ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ : ℤ)) := by
    simp only [G]
    rw [dif_pos (by simp)]
  rw [hGv]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  have hxmem : x ∈ (insert v A : Set W) := by simp [hx]
  have hGx : G x = (deg B.G (f x) : ℝ) ^
      ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) ⟨x, hxmem⟩ : ℤ)) := by
    simp only [G]
    rw [dif_pos hxmem]
  rw [hGx, deg_induce_S1_eq_of_mem_A H v A hnoCross hx]

lemma rawWeight_induce_S2
    (H : SimpleGraph W) (B : BipartiteHost V) (v : W) (A : Finset W) (hvA : v ∉ A)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    (f : W → V) :
    rawWeight (H.induce (↑(Finset.univ \ A) : Set W)) B
        (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) =
      (deg B.G (f v) : ℝ) ^
          ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W))
            ⟨v, by simp [hvA]⟩ : ℤ)) *
        ∏ x ∈ Finset.univ \ (insert v A : Finset W),
          (deg B.G (f x) : ℝ) ^ ((1 : ℤ) - (deg H x : ℤ)) := by
  classical
  let U : Finset W := Finset.univ \ (insert v A : Finset W)
  let G : W → ℝ := fun x =>
    if hx : x ∈ (↑(Finset.univ \ A) : Set W) then
      (deg B.G (f x) : ℝ) ^
        ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W)) ⟨x, hx⟩ : ℤ))
    else 1
  have hterm : (∏ x : ↥(↑(Finset.univ \ A) : Set W),
        (deg B.G (f x.1) : ℝ) ^
          ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W)) x : ℤ)))
      = ∏ x : ↥(↑(Finset.univ \ A) : Set W), G x.1 := by
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [G]
    rw [dif_pos x.2]
  have hsub : (∏ x ∈ Finset.univ \ A, G x) =
      ∏ x : ↥(↑(Finset.univ \ A) : Set W), G x.1 := by
    rw [Finset.prod_subtype (s := Finset.univ \ A)
      (p := fun x => x ∈ (↑(Finset.univ \ A) : Set W)) (h := fun x => by simp) (f := G)]
  unfold rawWeight
  rw [hterm]
  conv_lhs => rw [← hsub]
  conv_lhs => rw [show (Finset.univ \ A : Finset W) =
      insert v U from S2_eq_insert_sdiff hvA]
  rw [Finset.prod_insert]
  · have hGv : G v = (deg B.G (f v) : ℝ) ^
        ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W))
          ⟨v, by simp [hvA]⟩ : ℤ)) := by
      simp only [G]
      rw [dif_pos (by simp [hvA])]
    rw [hGv]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxS2 : x ∈ Finset.univ \ A := mem_S2_of_mem_compl_S1 hx
    have hxne : x ≠ v := ne_v_of_mem_compl_S1 hx
    have hxmem : x ∈ (↑(Finset.univ \ A) : Set W) := by simpa using hxS2
    have hGx : G x = (deg B.G (f x) : ℝ) ^
        ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W)) ⟨x, hxmem⟩ : ℤ)) := by
      simp only [G]
      rw [dif_pos hxmem]
    rw [hGx, deg_induce_S2_eq_of_mem H v A hnoCross hxS2 hxne]
  · intro h
    have hmem : v ∈ U := h
    exact ne_v_of_mem_compl_S1 hmem rfl

/-! ### Edge splitting -/

lemma adj_mem_S1_or_S2
    (H : SimpleGraph W) (v : W) (A : Finset W)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    {u w : W} (huv : H.Adj u w) :
    (u ∈ insert v A ∧ w ∈ insert v A) ∨
      (u ∈ Finset.univ \ A ∧ w ∈ Finset.univ \ A) := by
  by_cases hu : u ∈ insert v A
  · by_cases hw : w ∈ insert v A
    · exact Or.inl ⟨hu, hw⟩
    · right
      have hw2 : w ∈ Finset.univ \ A := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ w, ?_⟩
        intro hwA
        exact hw (Finset.mem_insert_of_mem hwA)
      have hu2 : u ∈ Finset.univ \ A := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ u, ?_⟩
        intro huA
        have hwU : w ∈ Finset.univ \ (insert v A : Finset W) := by
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ w, hw⟩
        exact hnoCross u huA w hwU huv
      exact ⟨hu2, hw2⟩
  · right
    have hu2 : u ∈ Finset.univ \ A := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ u, ?_⟩
      intro huA
      exact hu (Finset.mem_insert_of_mem huA)
    have hw2 : w ∈ Finset.univ \ A := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ w, ?_⟩
      intro hwA
      have huU : u ∈ Finset.univ \ (insert v A : Finset W) := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ u, hu⟩
      exact hnoCross w hwA u huU huv.symm
    exact ⟨hu2, hw2⟩

lemma isClassHom_of_restrictions
    (H : SimpleGraph W) (colH : W → Bool) (v : W) (A : Finset W)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    (B : BipartiteHost V) (f : W → V)
    (hc1 : IsClassHom (H.induce (insert v A : Set W))
      (fun x : ↥(insert v A : Set W) => colH x.1) B
      (fun x : ↥(insert v A : Set W) => f x.1))
    (hc2 : IsClassHom (H.induce (↑(Finset.univ \ A) : Set W))
      (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1) B
      (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1)) :
    IsClassHom H colH B f := by
  constructor
  · intro w
    rcases mem_S1_or_mem_S2 v A w with hw1 | hw2
    · exact hc1.1 ⟨w, by simpa using hw1⟩
    · exact hc2.1 ⟨w, by simpa using hw2⟩
  · intro u w huv
    rcases adj_mem_S1_or_S2 H v A hnoCross huv with ⟨hu1, hw1⟩ | ⟨hu2, hw2⟩
    · have hadj : (H.induce (insert v A : Set W)).Adj
          ⟨u, by simpa using hu1⟩ ⟨w, by simpa using hw1⟩ := by simpa using huv
      exact hc1.2 hadj
    · have hadj : (H.induce (↑(Finset.univ \ A) : Set W)).Adj
          ⟨u, by simpa using hu2⟩ ⟨w, by simpa using hw2⟩ := by simpa using huv
      exact hc2.2 hadj

/-! ### The pointwise factorisation -/

theorem treeHomMass_split
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (v : W) (A : Finset W) (hvA : v ∉ A)
    (hH1 : (H.induce (insert v A : Set W)).IsTree)
    (hH2 : (H.induce (↑(Finset.univ \ A) : Set W)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    (f : W → V) :
    treeHomMass H colH B f =
      treeHomMass (H.induce (insert v A : Set W))
          (fun x : ↥(insert v A : Set W) => colH x.1) B
          (fun x : ↥(insert v A : Set W) => f x.1) *
        treeHomMass (H.induce (↑(Finset.univ \ A) : Set W))
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1) B
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) /
        (deg B.G (f v) : ℝ) := by
  classical
  by_cases hc : IsClassHom H colH B f
  · have hc1 : IsClassHom (H.induce (insert v A : Set W))
        (fun x : ↥(insert v A : Set W) => colH x.1) B
        (fun x : ↥(insert v A : Set W) => f x.1) := by
      constructor
      · intro x
        exact hc.1 x.1
      · intro x y hxy
        exact hc.2 (show H.Adj x.1 y.1 from hxy)
    have hc2 : IsClassHom (H.induce (↑(Finset.univ \ A) : Set W))
        (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1) B
        (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) := by
      constructor
      · intro x
        exact hc.1 x.1
      · intro x y hxy
        exact hc.2 (show H.Adj x.1 y.1 from hxy)
    simp only [treeHomMass, if_pos hc, if_pos hc1, if_pos hc2]
    have hH := rawWeight_split_cover H B v A hvA f
    have h1 := rawWeight_induce_S1 H B v A hvA hnoCross f
    have h2 := rawWeight_induce_S2 H B v A hvA hnoCross f
    have hdegv := deg_split_at_v H v A hvA
    have hcne : (deg B.G (f v) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hpos (f v)))
    have hzpow : (deg B.G (f v) : ℝ) ^ ((1 : ℤ) - (deg H v : ℤ)) =
        (deg B.G (f v) : ℝ) ^
            ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ : ℤ)) *
          (deg B.G (f v) : ℝ) ^
            ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W))
              ⟨v, by simp [hvA]⟩ : ℤ)) /
          (deg B.G (f v) : ℝ) := by
      let c : ℝ := (deg B.G (f v) : ℝ)
      have hcne' : c ≠ 0 := by simpa [c] using hcne
      have hexp : ((1 : ℤ) - (deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ : ℤ)) +
          ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W))
            ⟨v, by simp [hvA]⟩ : ℤ)) =
          ((1 : ℤ) - (deg H v : ℤ)) + 1 := by
        have hdv : (deg H v : ℤ) =
            (deg (H.induce (insert v A : Set W)) ⟨v, by simp⟩ : ℤ) +
            (deg (H.induce (↑(Finset.univ \ A) : Set W)) ⟨v, by simp [hvA]⟩ : ℤ) := by
          exact_mod_cast hdegv
        omega
      change c ^ ((1 : ℤ) - (deg H v : ℤ)) = _
      rw [div_eq_mul_inv]
      have hprod : c ^ ((1 : ℤ) - (deg (H.induce (insert v A : Set W))
            ⟨v, by simp⟩ : ℤ)) *
          c ^ ((1 : ℤ) - (deg (H.induce (↑(Finset.univ \ A) : Set W))
            ⟨v, by simp [hvA]⟩ : ℤ)) = c ^ (((1 : ℤ) - (deg H v : ℤ)) + 1) := by
        rw [← zpow_add₀ hcne']
        rw [hexp]
      rw [hprod, zpow_add₀ hcne', zpow_one, mul_assoc, mul_inv_cancel₀ hcne', mul_one]
    rw [hH, h1, h2, hzpow]
    ring
  · have hleft : treeHomMass H colH B f = 0 := by simp [treeHomMass, hc]
    rw [hleft]
    by_cases hc1 : IsClassHom (H.induce (insert v A : Set W))
        (fun x : ↥(insert v A : Set W) => colH x.1) B
        (fun x : ↥(insert v A : Set W) => f x.1)
    · have hc2not : ¬ IsClassHom (H.induce (↑(Finset.univ \ A) : Set W))
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1) B
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) := by
        intro hc2
        exact hc (isClassHom_of_restrictions H colH v A hnoCross B f hc1 hc2)
      have h2z : treeHomMass (H.induce (↑(Finset.univ \ A) : Set W))
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1) B
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) = 0 := by
        unfold treeHomMass
        rw [if_neg hc2not]
      rw [h2z]
      simp
    · have h1z : treeHomMass (H.induce (insert v A : Set W))
          (fun x : ↥(insert v A : Set W) => colH x.1) B
          (fun x : ↥(insert v A : Set W) => f x.1) = 0 := by
        unfold treeHomMass
        rw [if_neg hc1]
      rw [h1z]
      simp

/-! ### The normalised law identity -/

theorem treeHomLaw_split
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (v : W) (A : Finset W) (hvA : v ∉ A)
    (hH1 : (H.induce (insert v A : Set W)).IsTree)
    (hH2 : (H.induce (↑(Finset.univ \ A) : Set W)).IsTree)
    (hnoCross : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (insert v A : Finset W), ¬ H.Adj a b)
    (f : W → V) (a : V) (hfv : f v = a) :
    (treeHomLaw H hH colH hcolH B hpos hE).mass f =
      (treeHomLaw (H.induce (insert v A : Set W)) hH1
          (fun x : ↥(insert v A : Set W) => colH x.1)
          (by intro x y hxy; exact hcolH (show H.Adj x.1 y.1 from hxy))
          B hpos hE).mass
        (fun x : ↥(insert v A : Set W) => f x.1) *
      (treeHomLaw (H.induce (↑(Finset.univ \ A) : Set W)) hH2
          (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1)
          (by intro x y hxy; exact hcolH (show H.Adj x.1 y.1 from hxy))
          B hpos hE).mass
        (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) /
    ((deg B.G a : ℝ) / (ecard B.G : ℝ)) := by
  classical
  subst hfv
  have hsplit := treeHomMass_split H hH colH hcolH B hpos hE v A hvA hH1 hH2 hnoCross f
  have he : (ecard B.G : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hE)
  have hc : (deg B.G (f v) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hpos (f v)))
  change treeHomMass H colH B f / (ecard B.G : ℝ) =
    (treeHomMass (H.induce (insert v A : Set W))
        (fun x : ↥(insert v A : Set W) => colH x.1) B
        (fun x : ↥(insert v A : Set W) => f x.1) / (ecard B.G : ℝ)) *
      (treeHomMass (H.induce (↑(Finset.univ \ A) : Set W))
        (fun x : ↥(↑(Finset.univ \ A) : Set W) => colH x.1) B
        (fun x : ↥(↑(Finset.univ \ A) : Set W) => f x.1) / (ecard B.G : ℝ)) /
      ((deg B.G (f v) : ℝ) / (ecard B.G : ℝ))
  rw [hsplit]
  field_simp [he, hc]

end LeafCondition
