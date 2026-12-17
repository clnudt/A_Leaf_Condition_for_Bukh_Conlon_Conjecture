import LeafCondition.Prob
import Mathlib

/-!
# Abstract packing lemma

The combinatorial content of Lemma 2.6 of the paper.  A finite weighted family of
injective maps `J → V` with total mass at least `τ` and single-entry atoms at
most `δ` contains a pairwise disjoint subfamily of size comparable to `τ / δ`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

/-- A packing lemma for finite weighted families of injective maps. -/
theorem exists_packing [Nonempty J] (w : (J → V) → ℝ) (F : Finset V) (τ δ : ℝ)
    (hw : ∀ f : J → V, 0 ≤ w f)
    (hτ : 0 < τ)
    (htotal : τ ≤ ∑ f : J → V, w f)
    (hatom : ∀ (v : J) (a : V),
      (∑ f : J → V, if f v = a then w f else 0) ≤ δ)
    (hsupp : ∀ f : J → V, w f ≠ 0 → Function.Injective f) :
    ∃ S : Finset (J → V),
      (∀ f ∈ S, 0 < w f) ∧
      (∀ f ∈ S, Function.Injective f) ∧
      (∀ f ∈ S, Disjoint (Finset.univ.image f) F) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (Finset.univ.image f) (Finset.univ.image g)) ∧
      τ ≤ (Fintype.card J : ℝ) ^ 2 * δ * (S.card : ℝ) +
        (Fintype.card J : ℝ) * δ * (F.card : ℝ) := by
  classical
  let img : (J → V) → Finset V := fun f => Finset.univ.image f
  let cand : Finset (J → V) :=
    Finset.univ.filter (fun f => w f ≠ 0 ∧ Disjoint (img f) F)
  let fam : Finset (Finset (J → V)) :=
    Finset.univ.filter (fun S =>
      (∀ f ∈ S, f ∈ cand) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g → Disjoint (img f) (img g)))
  have hfam_nonempty : fam.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [fam]
  obtain ⟨S, hSfam, hSmax⟩ :=
    Finset.exists_max_image fam (fun S : Finset (J → V) => S.card) hfam_nonempty
  have hSprop :
      (∀ f ∈ S, f ∈ cand) ∧
        (∀ f ∈ S, ∀ g ∈ S, f ≠ g → Disjoint (img f) (img g)) :=
    (Finset.mem_filter.mp hSfam).2
  have hSsub := hSprop.1
  have hSdisj := hSprop.2
  have hcandMem : ∀ f : J → V, f ∈ cand ↔ w f ≠ 0 ∧ Disjoint (img f) F := by
    intro f
    simp [cand]
  have hS_w : ∀ f ∈ S, 0 < w f := by
    intro f hf
    have hf' : w f ≠ 0 ∧ Disjoint (img f) F := (hcandMem f).mp (hSsub f hf)
    exact lt_of_le_of_ne (hw f) (Ne.symm hf'.1)
  have hS_inj : ∀ f ∈ S, Function.Injective f := by
    intro f hf
    exact hsupp f (ne_of_gt (hS_w f hf))
  have hS_F : ∀ f ∈ S, Disjoint (img f) F := by
    intro f hf
    exact ((hcandMem f).mp (hSsub f hf)).2
  let U : Finset V := S.biUnion img
  have hcover : ∀ f ∈ cand, ∃ (v : J) (a : V), a ∈ U ∧ f v = a := by
    intro f hf
    by_cases hfS : f ∈ S
    · obtain ⟨v₀⟩ := ‹Nonempty J›
      refine ⟨v₀, f v₀, ?_, rfl⟩
      exact Finset.mem_biUnion.mpr
        ⟨f, hfS, Finset.mem_image.mpr ⟨v₀, Finset.mem_univ _, rfl⟩⟩
    · by_contra hnot
      have hdisj_fU : Disjoint (img f) U := by
        rw [Finset.disjoint_left]
        intro x hxf hxU
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hxf
        exact hnot ⟨v, f v, hxU, rfl⟩
      have hdisj_fS : ∀ g ∈ S, Disjoint (img f) (img g) := by
        intro g hg
        rw [Finset.disjoint_left]
        intro x hxf hxg
        exact Finset.disjoint_left.mp hdisj_fU hxf
          (Finset.mem_biUnion.mpr ⟨g, hg, hxg⟩)
      have hins : insert f S ∈ fam := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro h hh
          rw [Finset.mem_insert] at hh
          rcases hh with rfl | hhS
          · exact hf
          · exact hSsub h hhS
        · intro a ha b hb hab
          rw [Finset.mem_insert] at ha hb
          rcases ha with rfl | haS
          · rcases hb with rfl | hbS
            · exact (hab rfl).elim
            · exact hdisj_fS b hbS
          · rcases hb with rfl | hbS
            · exact (hdisj_fS a haS).symm
            · exact hSdisj a haS b hbS hab
      have hle : (insert f S).card ≤ S.card := hSmax (insert f S) hins
      have hcard : S.card < (insert f S).card := by
        rw [Finset.card_insert_of_notMem hfS]
        omega
      omega
  have hweight_le_atom : ∀ (f : J → V) (A : Finset V),
      (∃ (v : J) (a : V), a ∈ A ∧ f v = a) →
        w f ≤ ∑ v : J, ∑ a ∈ A, (if f v = a then w f else 0) := by
    intro f A h
    obtain ⟨v₀, a₀, ha₀A, hfa⟩ := h
    calc
      w f = ∑ a ∈ A, (if f v₀ = a then w f else 0) := by
        rw [Finset.sum_eq_single a₀]
        · simp [hfa]
        · intro b _ hba
          rw [hfa]
          have hab : a₀ ≠ b := fun h => hba h.symm
          simp [hab]
        · intro hna
          exact absurd ha₀A hna
      _ ≤ ∑ v : J, ∑ a ∈ A, (if f v = a then w f else 0) := by
        refine Finset.single_le_sum
          (f := fun v => ∑ a ∈ A, (if f v = a then w f else 0)) ?_
          (Finset.mem_univ v₀)
        intro v _
        refine Finset.sum_nonneg (fun a _ => ?_)
        split_ifs <;> simp [hw f]
  let badSum : ℝ :=
    ∑ v : J, ∑ a ∈ F, (∑ f : J → V, if f v = a then w f else 0)
  have hpoint_bad : ∀ f : J → V,
      (if f ∈ cand then 0 else w f) ≤
        ∑ v : J, ∑ a ∈ F, (if f v = a then w f else 0) := by
    intro f
    have hnonneg :
        0 ≤ ∑ v : J, ∑ a ∈ F, (if f v = a then w f else 0) := by
      refine Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun a _ => ?_))
      split_ifs <;> simp [hw f]
    by_cases hfc : f ∈ cand
    · simpa [hfc] using hnonneg
    · rw [if_neg hfc]
      by_cases hw0 : w f = 0
      · simpa [hw0] using hnonneg
      · have hnotdisj : ¬ Disjoint (img f) F := by
          intro hdisj
          exact hfc ((hcandMem f).mpr ⟨hw0, hdisj⟩)
        obtain ⟨a, haImg, haF⟩ := Finset.not_disjoint_iff.mp hnotdisj
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp haImg
        exact hweight_le_atom f F ⟨v, f v, haF, rfl⟩
  have hsplit : (∑ f : J → V, w f) ≤
      (∑ f ∈ cand, w f) + badSum := by
    have hsum_comm_bad :
        (∑ f : J → V, ∑ v : J, ∑ a ∈ F,
            (if f v = a then w f else 0)) = badSum := by
      calc
        ∑ f : J → V, ∑ v : J, ∑ a ∈ F,
            (if f v = a then w f else 0)
            = ∑ v : J, ∑ f : J → V, ∑ a ∈ F,
                (if f v = a then w f else 0) := Finset.sum_comm
        _ = ∑ v : J, ∑ a ∈ F, ∑ f : J → V,
              (if f v = a then w f else 0) := by
            apply Finset.sum_congr rfl
            intro v _
            exact Finset.sum_comm
        _ = badSum := rfl
    calc
      ∑ f : J → V, w f
          = ∑ f : J → V,
              ((if f ∈ cand then w f else 0) +
                (if f ∈ cand then 0 else w f)) := by
            apply Finset.sum_congr rfl
            intro f _
            split_ifs <;> ring
      _ = (∑ f : J → V, if f ∈ cand then w f else 0) +
            ∑ f : J → V, if f ∈ cand then 0 else w f :=
            Finset.sum_add_distrib
      _ = (∑ f ∈ cand, w f) +
            ∑ f : J → V, if f ∈ cand then 0 else w f := by
            rw [Fintype.sum_ite_mem]
      _ ≤ (∑ f ∈ cand, w f) +
            ∑ f : J → V, ∑ v : J, ∑ a ∈ F,
              (if f v = a then w f else 0) := by
            exact add_le_add (le_refl _)
              (Finset.sum_le_sum (fun f _ => hpoint_bad f))
      _ = (∑ f ∈ cand, w f) + badSum := by rw [hsum_comm_bad]
  have hbad : badSum ≤
      (Fintype.card J : ℝ) * δ * (F.card : ℝ) := by
    calc
      badSum ≤ ∑ v : J, ∑ a ∈ F, δ := by
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro a _
        exact hatom v a
      _ = (Fintype.card J : ℝ) * δ * (F.card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have htotal_C : τ ≤ (∑ f ∈ cand, w f) +
      (Fintype.card J : ℝ) * δ * (F.card : ℝ) := by
    calc
      τ ≤ ∑ f : J → V, w f := htotal
      _ ≤ (∑ f ∈ cand, w f) + badSum := hsplit
      _ ≤ (∑ f ∈ cand, w f) +
            (Fintype.card J : ℝ) * δ * (F.card : ℝ) :=
            add_le_add (le_refl _) hbad
  have hpoint_good : ∀ f ∈ cand,
      w f ≤ ∑ v : J, ∑ a ∈ U, (if f v = a then w f else 0) := by
    intro f hf
    exact hweight_le_atom f U (hcover f hf)
  have hswap :
      (∑ f ∈ cand, ∑ v : J, ∑ a ∈ U,
          (if f v = a then w f else 0)) =
        ∑ v : J, ∑ a ∈ U, ∑ f ∈ cand,
          (if f v = a then w f else 0) := by
    calc
      ∑ f ∈ cand, ∑ v : J, ∑ a ∈ U,
          (if f v = a then w f else 0)
          = ∑ v : J, ∑ f ∈ cand, ∑ a ∈ U,
              (if f v = a then w f else 0) := Finset.sum_comm
      _ = ∑ v : J, ∑ a ∈ U, ∑ f ∈ cand,
            (if f v = a then w f else 0) := by
          apply Finset.sum_congr rfl
          intro v _
          exact Finset.sum_comm
  have hgood2 :
      (∑ v : J, ∑ a ∈ U, ∑ f ∈ cand,
          (if f v = a then w f else 0)) ≤
        ∑ v : J, ∑ a ∈ U, δ := by
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro a _
    calc
      ∑ f ∈ cand, (if f v = a then w f else 0)
          ≤ ∑ f : J → V, (if f v = a then w f else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ cand) ?_
            intro x _ _
            split_ifs <;> simp [hw x]
      _ ≤ δ := hatom v a
  have hgood : (∑ f ∈ cand, w f) ≤
      (Fintype.card J : ℝ) * δ * (U.card : ℝ) := by
    calc
      (∑ f ∈ cand, w f)
          ≤ ∑ f ∈ cand, ∑ v : J, ∑ a ∈ U,
              (if f v = a then w f else 0) :=
            Finset.sum_le_sum (fun f hf => hpoint_good f hf)
      _ = ∑ v : J, ∑ a ∈ U, ∑ f ∈ cand,
            (if f v = a then w f else 0) := hswap
      _ ≤ ∑ v : J, ∑ a ∈ U, δ := hgood2
      _ = (Fintype.card J : ℝ) * δ * (U.card : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hδ : 0 ≤ δ := by
    have hV : Nonempty V := by
      by_contra hV
      haveI : IsEmpty V := ⟨fun a => hV ⟨a⟩⟩
      haveI : IsEmpty (J → V) := by
        refine ⟨fun f => ?_⟩
        obtain ⟨v⟩ := ‹Nonempty J›
        exact isEmptyElim (f v)
      have hzero : (∑ f : J → V, w f) = 0 := by
        simp
      have hle0 : τ ≤ 0 := by
        simpa [hzero] using htotal
      linarith
    obtain ⟨a₀⟩ := hV
    obtain ⟨v₀⟩ := ‹Nonempty J›
    have hnn :
        0 ≤ (∑ f : J → V, if f v₀ = a₀ then w f else 0) := by
      refine Finset.sum_nonneg (fun f _ => ?_)
      split_ifs <;> simp [hw f]
    have := hatom v₀ a₀
    linarith
  have hUcard_nat : U.card ≤ S.card * Fintype.card J := by
    change (S.biUnion img).card ≤ S.card * Fintype.card J
    calc
      (S.biUnion img).card ≤ ∑ g ∈ S, (img g).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ g ∈ S, Fintype.card J := by
        apply Finset.sum_le_sum
        intro g _
        simpa [img] using
          (Finset.card_image_le (s := (Finset.univ : Finset J)) (f := g))
      _ = S.card * Fintype.card J := by
        simp [Finset.sum_const, mul_comm]
  have hUcard : (U.card : ℝ) ≤ (S.card : ℝ) * (Fintype.card J : ℝ) := by
    exact_mod_cast hUcard_nat
  have hj_nonneg : (0 : ℝ) ≤ (Fintype.card J : ℝ) := by
    exact_mod_cast Nat.zero_le (Fintype.card J)
  have hUbound : (Fintype.card J : ℝ) * δ * (U.card : ℝ) ≤
      (Fintype.card J : ℝ) ^ 2 * δ * (S.card : ℝ) := by
    calc
      (Fintype.card J : ℝ) * δ * (U.card : ℝ)
          ≤ (Fintype.card J : ℝ) * δ *
              ((S.card : ℝ) * (Fintype.card J : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hUcard
              (mul_nonneg hj_nonneg hδ)
      _ = (Fintype.card J : ℝ) ^ 2 * δ * (S.card : ℝ) := by ring
  have hCbound : (∑ f ∈ cand, w f) ≤
      (Fintype.card J : ℝ) ^ 2 * δ * (S.card : ℝ) :=
    hgood.trans hUbound
  have hfinal : τ ≤ (Fintype.card J : ℝ) ^ 2 * δ * (S.card : ℝ) +
      (Fintype.card J : ℝ) * δ * (F.card : ℝ) := by
    calc
      τ ≤ (∑ f ∈ cand, w f) +
            (Fintype.card J : ℝ) * δ * (F.card : ℝ) := htotal_C
      _ ≤ (Fintype.card J : ℝ) ^ 2 * δ * (S.card : ℝ) +
            (Fintype.card J : ℝ) * δ * (F.card : ℝ) := by
            exact add_le_add hCbound (le_refl _)
  refine ⟨S, hS_w, hS_inj, ?_, ?_, hfinal⟩
  · intro f hf
    simpa [img] using hS_F f hf
  · intro f hf g hg hne
    simpa [img] using hSdisj f hf g hg hne

end LeafCondition
