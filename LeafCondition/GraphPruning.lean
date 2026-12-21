import LeafCondition.Basic
import Mathlib

/-!
# Graph pruning and bounded-degree independent sets

The elementary graph manipulations used in the registration argument of
Lemma 3.2 of the paper.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Removing a vertex deletes exactly its degree-many edges. -/
lemma edgeFinset_card_induce_compl_add_degree (G : SimpleGraph X) (v : X) :
    G.edgeFinset.card = (G.induce (({v}ᶜ) : Set X)).edgeFinset.card + G.degree v := by
  classical
  have h1 :=
    SimpleGraph.card_edgeFinset_induce_compl_singleton G v
  have h2 :=
    SimpleGraph.card_edgeFinset_deleteIncidenceSet G v
  have hle :=
    SimpleGraph.degree_le_card_edgeFinset G v
  rw [h1, h2, Nat.sub_add_cancel hle]

lemma exists_min_degree_of_all_ge (G : SimpleGraph X) (r : ℕ)
    (hdeg : ∀ v : X, r ≤ G.degree v) :
    ∃ S : Finset X,
      (∀ x : ↥(S : Set X), r ≤ (G.induce (S : Set X)).degree x) ∧
      G.edgeFinset.card ≤ (G.induce (S : Set X)).edgeFinset.card +
        (Fintype.card X - S.card) * r := by
  classical
  let S : Finset X := Finset.univ
  let e : ↥(S : Set X) ≃ X :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, by simp [S]⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  let iso : (G.induce (S : Set X)) ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rfl }
  refine ⟨S, ?_, ?_⟩
  · intro x
    have hxdeg : (G.induce (S : Set X)).degree x = G.degree x.1 := by
      rw [← iso.degree_eq x]
      rfl
    rw [hxdeg]
    exact hdeg x.1
  · have hedge : (G.induce (S : Set X)).edgeFinset.card = G.edgeFinset.card :=
      iso.card_edgeFinset_eq
    rw [hedge]
    have hS : S.card = Fintype.card X := by simp [S]
    rw [hS]
    simp

lemma exists_min_degree_induce_aux (r : ℕ) :
    ∀ (n : ℕ) {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X),
      Fintype.card X = n →
      ∃ S : Finset X,
        (∀ x : ↥(S : Set X), r ≤ (G.induce (S : Set X)).degree x) ∧
        G.edgeFinset.card ≤ (G.induce (S : Set X)).edgeFinset.card +
          (Fintype.card X - S.card) * r := by
  intro n
  induction n with
  | zero =>
      intro X _ _ G h
      classical
      haveI : IsEmpty X := Fintype.card_eq_zero_iff.mp h
      exact exists_min_degree_of_all_ge G r (fun v => isEmptyElim v)
  | succ n ih =>
      intro X _ _ G h
      classical
      by_cases hdeg : ∀ v : X, r ≤ G.degree v
      · exact exists_min_degree_of_all_ge G r hdeg
      · push_neg at hdeg
        obtain ⟨v, hv⟩ := hdeg
        let Y := ↥({v}ᶜ : Set X)
        let G' : SimpleGraph Y := G.induce ({v}ᶜ : Set X)
        have hcardY : Fintype.card Y = n := by
          dsimp [Y]
          rw [Fintype.card_compl_set]
          have h1 : Fintype.card ↥({v} : Set X) = 1 := by
            simp
          omega
        obtain ⟨S', hS'deg, hS'edge⟩ := ih G' hcardY
        rw [hcardY] at hS'edge
        let S : Finset X := S'.image (fun y : Y => y.1)
        have hScard : S.card = S'.card := by
          dsimp [S]
          exact Finset.card_image_of_injective S' (fun a b hab => Subtype.ext hab)
        let f : ↥S' → ↥S := fun x =>
          ⟨x.1.1, by
            dsimp [S]
            exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        have hf : Function.Bijective f := by
          constructor
          · intro x y hxy
            have hval : x.1.1 = y.1.1 :=
              congrArg (fun z : ↥S => z.1) hxy
            exact Subtype.ext (Subtype.ext hval)
          · intro y
            rcases Finset.mem_image.mp y.2 with ⟨z, hz, hzy⟩
            refine ⟨⟨z, hz⟩, ?_⟩
            apply Subtype.ext
            exact hzy
        let e : ↥S' ≃ ↥S := Equiv.ofBijective f hf
        let iso : (G'.induce (S' : Set Y)) ≃g (G.induce (S : Set X)) :=
          { toEquiv := e
            map_rel_iff' := by
              intro x y
              rfl }
        refine ⟨S, ?_, ?_⟩
        · intro y
          let x : ↥S' := e.symm y
          have hx : iso x = y := by
            change e x = y
            exact e.apply_symm_apply y
          have hdegree := iso.degree_eq x
          rw [hx] at hdegree
          rw [hdegree]
          exact hS'deg x
        · have hSle : S.card ≤ n := by
            rw [hScard, ← hcardY]
            exact Finset.card_le_univ S'
          have hdegvle : G.degree v ≤ r := le_of_lt hv
          have hsub : n + 1 - S.card = (n - S.card) + 1 := by
            omega
          have hdel := edgeFinset_card_induce_compl_add_degree G v
          rw [h]
          calc
            G.edgeFinset.card = G'.edgeFinset.card + G.degree v := by
              simpa [G'] using hdel
            _ ≤ ((G'.induce (S' : Set Y)).edgeFinset.card +
                  (n - S'.card) * r) + G.degree v :=
              Nat.add_le_add_right hS'edge _
            _ = (G.induce (S : Set X)).edgeFinset.card +
                  (n - S'.card) * r + G.degree v := by
              rw [iso.card_edgeFinset_eq]
            _ ≤ (G.induce (S : Set X)).edgeFinset.card +
                  (n - S.card) * r + r := by
              have htmp : (n - S'.card) * r + G.degree v ≤
                  (n - S.card) * r + r := by
                rw [hScard]
                exact Nat.add_le_add_left hdegvle _
              simp only [Nat.add_assoc]
              exact Nat.add_le_add_left htmp _
            _ = (G.induce (S : Set X)).edgeFinset.card +
                  (n + 1 - S.card) * r := by
              rw [hsub]
              ring

lemma exists_min_degree_induce (G : SimpleGraph X) (r : ℕ) :
    ∃ S : Finset X,
      (∀ x : ↥(S : Set X), r ≤ (G.induce (S : Set X)).degree x) ∧
      G.edgeFinset.card ≤ (G.induce (S : Set X)).edgeFinset.card +
        Fintype.card X * r := by
  classical
  obtain ⟨S, hdeg, hbound⟩ :=
    exists_min_degree_induce_aux r (Fintype.card X) G rfl
  refine ⟨S, hdeg, ?_⟩
  have hle : (Fintype.card X - S.card) * r ≤ Fintype.card X * r :=
    Nat.mul_le_mul_right r (Nat.sub_le _ _)
  exact hbound.trans (Nat.add_le_add_left hle _)

/-- Retain a vertex if it is marked and none of its neighbours is marked. -/
noncomputable def keep (H : SimpleGraph X) (M : Finset X) : Finset X :=
  Finset.univ.filter (fun x => x ∈ M ∧ ∀ y ∈ nbrs H x, y ∉ M)

lemma mem_keep {H : SimpleGraph X} {M : Finset X} {x : X} :
    x ∈ keep H M ↔ x ∈ M ∧ ∀ y ∈ nbrs H x, y ∉ M := by
  classical
  simp [keep]

lemma keep_independent (H : SimpleGraph X) (M : Finset X) :
    ∀ x ∈ keep H M, ∀ y ∈ keep H M, ¬ H.Adj x y := by
  classical
  intro x hx y hy hxy
  have hx' := (mem_keep).mp hx
  have hy' := (mem_keep).mp hy
  have hyN : y ∈ nbrs H x := mem_nbrs.mpr hxy
  exact hx'.2 y hyN hy'.1

lemma card_markings_keep_pair (H : SimpleGraph X) (L : ℕ)
    (hL : ∀ x, (nbrs H x).card ≤ L) {x y : X}
    (hxy : x ≠ y) (hnadj : ¬ H.Adj x y) :
    let T := insert x (insert y (nbrs H x ∪ nbrs H y))
    (Finset.univ.filter (fun M : Finset X =>
      x ∈ M ∧ y ∈ M ∧
        (∀ z ∈ nbrs H x, z ∉ M) ∧ (∀ z ∈ nbrs H y, z ∉ M))).card =
      2 ^ (Fintype.card X - T.card) := by
  classical
  intro T
  let A := nbrs H x ∪ nbrs H y
  have hxA : x ∉ A := by
    intro hxA
    rcases Finset.mem_union.mp hxA with hx | hx
    · exact (mem_nbrs.mp hx).ne rfl
    · exact hnadj (mem_nbrs.mp hx).symm
  have hyA : y ∉ A := by
    intro hyA
    rcases Finset.mem_union.mp hyA with hy | hy
    · exact hnadj (mem_nbrs.mp hy)
    · exact (mem_nbrs.mp hy).ne rfl
  have hInter : ∀ M : Finset X, x ∈ M → y ∈ M →
      (∀ z ∈ nbrs H x, z ∉ M) → (∀ z ∈ nbrs H y, z ∉ M) →
      M ∩ T = {x, y} := by
    intro M hxM hyM hnxM hnyM
    ext z
    have hR : z ∈ ({x, y} : Finset X) ↔ z = x ∨ z = y := by
      simp
    rw [hR]
    simp only [Finset.mem_inter, T, Finset.mem_insert]
    constructor
    · rintro ⟨hzM, hzxy⟩
      rcases hzxy with hz | hz | hzA
      · exact Or.inl hz
      · exact Or.inr hz
      · rcases Finset.mem_union.mp hzA with hzx | hzy
        · exact (hnxM z hzx hzM).elim
        · exact (hnyM z hzy hzM).elim
    · rintro (rfl | rfl)
      · exact ⟨hxM, by simp [T]⟩
      · exact ⟨hyM, by simp [T]⟩
  have hcard : (Finset.univ.filter (fun M : Finset X =>
      x ∈ M ∧ y ∈ M ∧
        (∀ z ∈ nbrs H x, z ∉ M) ∧ (∀ z ∈ nbrs H y, z ∉ M))).card =
      (Tᶜ).powerset.card := by
    refine Finset.card_bij (fun M hM => M \ T) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_powerset]
      intro z hz
      rw [Finset.mem_sdiff] at hz
      rw [Finset.mem_compl]
      exact hz.2
    · intro M1 hM1 M2 hM2 hEq
      have hM1P := (Finset.mem_filter.mp hM1).2
      have hM2P := (Finset.mem_filter.mp hM2).2
      rcases hM1P with ⟨hxM1, hyM1, hnxM1, hnyM1⟩
      rcases hM2P with ⟨hxM2, hyM2, hnxM2, hnyM2⟩
      have hM1T := hInter M1 hxM1 hyM1 hnxM1 hnyM1
      have hM2T := hInter M2 hxM2 hyM2 hnxM2 hnyM2
      ext z
      by_cases hzT : z ∈ T
      · have h1 : z ∈ M1 ↔ z ∈ ({x, y} : Finset X) := by
          rw [← hM1T]
          simp [hzT]
        have h2 : z ∈ M2 ↔ z ∈ ({x, y} : Finset X) := by
          rw [← hM2T]
          simp [hzT]
        rw [h1, h2]
      · have h1 : z ∈ M1 ↔ z ∈ M1 \ T := by simp [hzT]
        have h2 : z ∈ M2 ↔ z ∈ M2 \ T := by simp [hzT]
        rw [h1, h2, hEq]
    · intro S hS
      have hST : S ⊆ Tᶜ := (Finset.mem_powerset.mp hS)
      refine ⟨insert x (insert y S), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp, by simp, ?_, ?_⟩
        · intro z hz hzM
          rcases Finset.mem_insert.mp hzM with hzx | hzM'
          · rw [hzx] at hz
            exact (mem_nbrs.mp hz).ne rfl
          · rcases Finset.mem_insert.mp hzM' with hzy | hzS
            · rw [hzy] at hz
              exact hnadj (mem_nbrs.mp hz)
            · have hzT : z ∈ T := by
                simp [T, A]
                exact Or.inr (Or.inr (Or.inl hz))
              exact (Finset.mem_compl.mp (hST hzS)) hzT
        · intro z hz hzM
          rcases Finset.mem_insert.mp hzM with hzx | hzM'
          · rw [hzx] at hz
            exact hnadj (mem_nbrs.mp hz).symm
          · rcases Finset.mem_insert.mp hzM' with hzy | hzS
            · rw [hzy] at hz
              exact (mem_nbrs.mp hz).ne rfl
            · have hzT : z ∈ T := by
                simp [T, A]
                exact Or.inr (Or.inr (Or.inr hz))
              exact (Finset.mem_compl.mp (hST hzS)) hzT
      · ext z
        constructor
        · intro hz
          rw [Finset.mem_sdiff] at hz
          rcases Finset.mem_insert.mp hz.1 with hzx | hzM'
          · rw [hzx] at hz
            exact (hz.2 (by simp [T])).elim
          · rcases Finset.mem_insert.mp hzM' with hzy | hzS
            · rw [hzy] at hz
              exact (hz.2 (by simp [T])).elim
            · exact hzS
        · intro hzS
          rw [Finset.mem_sdiff]
          refine ⟨?_, ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
          · exact Finset.mem_compl.mp (hST hzS)
  rw [hcard, Finset.card_powerset, Finset.card_compl]

lemma exists_independent_retaining (H : SimpleGraph X) (E : Finset (Sym2 X)) (L : ℕ)
    (hL : ∀ x, (nbrs H x).card ≤ L)
    (hE : ∀ e ∈ E, e.toFinset.card = 2 ∧
      ∀ x ∈ e.toFinset, ∀ y ∈ e.toFinset, x ≠ y → ¬ H.Adj x y) :
    ∃ S : Finset X,
      (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧
      E.card ≤ (E.filter (fun e => e.toFinset ⊆ S)).card * 2 ^ (2 * L + 2) := by
  classical
  let goodMarkings (e : Sym2 X) : Finset (Finset X) :=
    Finset.univ.filter (fun M : Finset X => e.toFinset ⊆ keep H M)
  have hper : ∀ e ∈ E,
      2 ^ Fintype.card X ≤ (goodMarkings e).card * 2 ^ (2 * L + 2) := by
    intro e he
    obtain ⟨hcard2, hnoAdj⟩ := hE e he
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard2
    have hnadj : ¬ H.Adj x y := by
      apply hnoAdj x ?_ y ?_ hxy
      · rw [heq]
        simp
      · rw [heq]
        simp
    have hfilter_eq : goodMarkings e =
        (Finset.univ.filter (fun M : Finset X =>
          x ∈ M ∧ y ∈ M ∧
            (∀ z ∈ nbrs H x, z ∉ M) ∧ (∀ z ∈ nbrs H y, z ∉ M))) := by
      dsimp [goodMarkings]
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]
      constructor
      · intro hsub
        have hxkeep : x ∈ keep H M := hsub (by simp)
        have hykeep : y ∈ keep H M := hsub (by simp)
        have hx' := mem_keep.mp hxkeep
        have hy' := mem_keep.mp hykeep
        exact ⟨hx'.1, hy'.1, hx'.2, hy'.2⟩
      · rintro ⟨hxM, hyM, hnx, hny⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_keep.mpr ⟨hxM, hnx⟩
        · exact mem_keep.mpr ⟨hyM, hny⟩
    rw [hfilter_eq]
    let T := insert x (insert y (nbrs H x ∪ nbrs H y))
    have hcount := card_markings_keep_pair H L hL hxy hnadj
    change (Finset.univ.filter (fun M : Finset X =>
      x ∈ M ∧ y ∈ M ∧
        (∀ z ∈ nbrs H x, z ∉ M) ∧ (∀ z ∈ nbrs H y, z ∉ M))).card *
      2 ^ (2 * L + 2) ≥ 2 ^ Fintype.card X
    rw [hcount]
    have hTcard : T.card ≤ 2 * L + 2 := by
      dsimp [T]
      have h1 := Finset.card_insert_le x (insert y (nbrs H x ∪ nbrs H y))
      have h2 := Finset.card_insert_le y (nbrs H x ∪ nbrs H y)
      have h3 := Finset.card_union_le (nbrs H x) (nbrs H y)
      have hxL := hL x
      have hyL := hL y
      omega
    have hTle : T.card ≤ Fintype.card X := by
      simpa using Finset.card_le_univ T
    have hexp : Fintype.card X ≤ (Fintype.card X - T.card) + (2 * L + 2) := by
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 2 > 0) hexp
    rw [Nat.pow_add] at hpow
    exact hpow
  have hsum : E.card * 2 ^ Fintype.card X ≤
      (∑ e ∈ E, (goodMarkings e).card) * 2 ^ (2 * L + 2) := by
    calc
      E.card * 2 ^ Fintype.card X = ∑ e ∈ E, 2 ^ Fintype.card X := by
        rw [Finset.sum_const]
        simp
      _ ≤ ∑ e ∈ E, (goodMarkings e).card * 2 ^ (2 * L + 2) :=
        Finset.sum_le_sum hper
      _ = (∑ e ∈ E, (goodMarkings e).card) * 2 ^ (2 * L + 2) := by
        rw [Finset.sum_mul]
  have hswap : (∑ e ∈ E, (goodMarkings e).card) =
      ∑ M : Finset X, (E.filter (fun e => e.toFinset ⊆ keep H M)).card := by
    have h1 : ∀ e, (goodMarkings e).card =
        ∑ M : Finset X, if e.toFinset ⊆ keep H M then 1 else 0 := by
      intro e
      dsimp [goodMarkings]
      rw [Finset.card_filter]
    calc
      ∑ e ∈ E, (goodMarkings e).card
          = ∑ e ∈ E, ∑ M : Finset X, if e.toFinset ⊆ keep H M then 1 else 0 := by
              exact Finset.sum_congr rfl fun e _ => h1 e
      _ = ∑ M : Finset X, ∑ e ∈ E, if e.toFinset ⊆ keep H M then 1 else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ M : Finset X, (E.filter (fun e => e.toFinset ⊆ keep H M)).card := by
              apply Finset.sum_congr rfl
              intro M _
              rw [Finset.card_filter]
  have havg : E.card * 2 ^ Fintype.card X ≤
      (∑ M : Finset X, (E.filter (fun e => e.toFinset ⊆ keep H M)).card) *
        2 ^ (2 * L + 2) := by
    simpa [hswap] using hsum
  have hclaim : ∃ M : Finset X,
      E.card ≤ (E.filter (fun e => e.toFinset ⊆ keep H M)).card * 2 ^ (2 * L + 2) := by
    by_contra hno
    push_neg at hno
    have hlt : ∑ M : Finset X,
        (E.filter (fun e => e.toFinset ⊆ keep H M)).card * 2 ^ (2 * L + 2) <
        ∑ M : Finset X, E.card := by
      refine Finset.sum_lt_sum_of_nonempty ?_ ?_
      · exact ⟨∅, Finset.mem_univ _⟩
      · intro M _
        exact hno M
    rw [← Finset.sum_mul] at hlt
    have hrhs : ∑ M : Finset X, E.card = 2 ^ Fintype.card X * E.card := by
      rw [Finset.sum_const]
      simp [Fintype.card_finset]
    rw [hrhs] at hlt
    have hcomm : E.card * 2 ^ Fintype.card X =
        2 ^ Fintype.card X * E.card := Nat.mul_comm _ _
    rw [hcomm] at havg
    omega
  obtain ⟨M, hM⟩ := hclaim
  exact ⟨keep H M, keep_independent H M, hM⟩

/-- In a graph with `E` edges, at most `2E/L` vertices can have degree greater
than `L` (in the cleared-denominator form). -/
lemma card_high_degree_mul_le (H : SimpleGraph X) (L : ℕ) :
    ((Finset.univ.filter (fun x : X => L < H.degree x)).card) * L ≤
      2 * H.edgeFinset.card := by
  classical
  let high : Finset X := Finset.univ.filter (fun x : X => L < H.degree x)
  change high.card * L ≤ 2 * H.edgeFinset.card
  have h1 : high.card * L = ∑ x ∈ high, L := by
    rw [Finset.sum_const]
    simp
  have h2 : ∑ x ∈ high, L ≤ ∑ x ∈ high, H.degree x := by
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.le_of_lt (Finset.mem_filter.mp hx).2
  have h3 : ∑ x ∈ high, H.degree x ≤ ∑ x : X, H.degree x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ high) ?_
    intro x _ _
    exact Nat.zero_le _
  have h4 : ∑ x : X, H.degree x = 2 * H.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges (G := H)
  rw [h1]
  exact h2.trans (h3.trans (le_of_eq h4))

end LeafCondition
