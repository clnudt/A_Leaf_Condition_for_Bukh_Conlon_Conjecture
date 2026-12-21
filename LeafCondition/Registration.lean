import LeafCondition.EmbeddingDefs
import LeafCondition.GraphPruning
import LeafCondition.HostBounds
import LeafCondition.SmallTree
import Mathlib

/-!
# Registration of groups of blow-up copies

The combinatorial registration objects used in the one-boundary argument
(Lemma 3.2 of the paper).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V' : Type*} [Fintype V'] [DecidableEq V']
variable {W : Type*} [Fintype W] [DecidableEq W]

namespace LeafRootedTree

variable (st : LeafRootedTree V')

/-- A specific class-preserving embedding of the `K`-fold rooted blow-up. -/
def IsClassCopy (K : ℕ) (B : BipartiteHost W) (φ : st.BlowupVertex K → W) : Prop :=
  Function.Injective φ ∧
    (∀ {a b : st.BlowupVertex K}, (st.blowup K).Adj a b → B.G.Adj (φ a) (φ b)) ∧
    (∀ a : st.BlowupVertex K, B.colour (φ a) = st.blowupColour K a)

/-- The image of the reference root. -/
def refImage (K : ℕ) (rstar : st.Root) (φ : st.BlowupVertex K → W) : W :=
  φ (Sum.inl rstar)

/-- The `K` reference edges of a group. -/
def groupRefEdges (K : ℕ) (rstar : st.Root) (y : st.Inner)
    (φ : st.BlowupVertex K → W) : Finset (W × W) :=
  Finset.univ.image (fun i : Fin K => (φ (Sum.inl rstar), φ (Sum.inr (i, y))))

/-- The non-reference root images of a group. -/
noncomputable def nonRefRoots (K : ℕ) (rstar : st.Root)
    (φ : st.BlowupVertex K → W) : Finset W :=
  (Finset.univ.filter (fun r : st.Root => r ≠ rstar)).image (fun r => φ (Sum.inl r))

lemma card_groupRefEdges (K : ℕ) (rstar : st.Root) (y : st.Inner)
    {φ : st.BlowupVertex K → W} (hφ : Function.Injective φ) :
    (st.groupRefEdges K rstar y φ).card = K := by
  classical
  unfold groupRefEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h2 : φ (Sum.inr (i, y)) = φ (Sum.inr (j, y)) := congrArg Prod.snd hij
    have h3 : (Sum.inr (i, y) : st.BlowupVertex K) = Sum.inr (j, y) := hφ h2
    have h4 : (i, y) = (j, y) := Sum.inr.inj h3
    exact congrArg Prod.fst h4

lemma card_nonRefRoots_le (K : ℕ) (rstar : st.Root)
    (φ : st.BlowupVertex K → W) :
    (st.nonRefRoots K rstar φ).card ≤ st.R.card := by
  classical
  unfold nonRefRoots
  calc
    ((Finset.univ.filter (fun r : st.Root => r ≠ rstar)).image
        (fun r => φ (Sum.inl r))).card
        ≤ (Finset.univ.filter (fun r : st.Root => r ≠ rstar)).card :=
          Finset.card_image_le
    _ ≤ Fintype.card st.Root := by
          simpa using Finset.card_le_univ
            (Finset.univ.filter (fun r : st.Root => r ≠ rstar))
    _ = st.R.card := by
          simpa [LeafRootedTree.Root] using Fintype.card_coe st.R

/-- The groups whose reference root has image `x`. -/
noncomputable def refGroupsAt (K : ℕ) (rstar : st.Root)
    (G : Finset (st.BlowupVertex K → W)) (x : W) :
    Finset (st.BlowupVertex K → W) :=
  G.filter (fun φ => st.refImage K rstar φ = x)

/-- The registration conditions used before the conflict-graph argument. -/
def RegistrationValid (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (G : Finset (st.BlowupVertex K → W)) : Prop :=
  (∀ φ ∈ G, st.IsClassCopy K B φ) ∧
    (∀ φ ∈ G, ∀ ψ ∈ G, φ ≠ ψ →
      Disjoint (st.groupRefEdges K rstar y φ) (st.groupRefEdges K rstar y ψ))

/-- The load of a vertex `z` among registered edges with tail `x`. -/
noncomputable def load (K : ℕ) (rstar : st.Root)
    (G : Finset (st.BlowupVertex K → W)) (x z : W) : ℕ :=
  ∑ φ ∈ G,
    if st.refImage K rstar φ = x ∧ z ∈ st.nonRefRoots K rstar φ then K else 0

/-- The registration load bound `load G x z ≤ ε d`. -/
def LoadBound (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) : Prop :=
  ∀ x z : W, (st.load K rstar G x z : ℝ) ≤ ε * B.avgDegree

/-- A registration satisfying the disjointness, copy and load conditions. -/
def GoodRegistration (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) : Prop :=
  st.RegistrationValid B K rstar y G ∧ st.LoadBound B K rstar ε G

/-- A maximal good registration. -/
def IsMaximalGood (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) : Prop :=
  st.GoodRegistration B K rstar y ε G ∧
    ∀ H, st.GoodRegistration B K rstar y ε H → G ⊆ H → H = G

/-- The set `F(x)` of nearly saturated vertices. -/
noncomputable def badRootSet (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (x : W) : Finset W :=
  Finset.univ.filter (fun z =>
    (st.load K rstar G x z : ℝ) > ε * B.avgDegree - (K : ℝ))

lemma load_le_of_subset (K : ℕ) (rstar : st.Root)
    {G H : Finset (st.BlowupVertex K → W)} (hsub : H ⊆ G) (x z : W) :
    st.load K rstar H x z ≤ st.load K rstar G x z := by
  classical
  unfold load
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro φ _ _
  split_ifs <;> simp

lemma goodRegistration_subset {B : BipartiteHost W} {K : ℕ} {rstar : st.Root}
    {y : st.Inner} {ε : ℝ} {G H : Finset (st.BlowupVertex K → W)}
    (hG : st.GoodRegistration B K rstar y ε G) (hsub : H ⊆ G) :
    st.GoodRegistration B K rstar y ε H := by
  rcases hG with ⟨hvalid, hload⟩
  refine ⟨?_, ?_⟩
  · refine ⟨fun φ hφ => hvalid.1 φ (hsub hφ), ?_⟩
    intro φ hφ ψ hψ hne
    exact hvalid.2 φ (hsub hφ) ψ (hsub hψ) hne
  · intro x z
    have hleNat := st.load_le_of_subset K rstar hsub x z
    have hleR : (st.load K rstar H x z : ℝ) ≤ (st.load K rstar G x z : ℝ) := by
      exact_mod_cast hleNat
    exact hleR.trans (hload x z)

theorem exists_maximal_good (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ G, st.IsMaximalGood B K rstar y ε G := by
  classical
  let allGroups : Finset (st.BlowupVertex K → W) := Finset.univ
  let cand : Finset (Finset (st.BlowupVertex K → W)) :=
    allGroups.powerset.filter (fun G => st.GoodRegistration B K rstar y ε G)
  have hdnonneg : 0 ≤ B.avgDegree := by
    unfold BipartiteHost.avgDegree
    exact div_nonneg (by positivity) (Nat.cast_nonneg _)
  have hempty : (∅ : Finset (st.BlowupVertex K → W)) ∈ cand := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_powerset]
      exact Finset.empty_subset _
    · refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro φ hφ
          simp at hφ
        · intro φ hφ
          simp at hφ
      · intro x z
        have hzero : st.load K rstar (∅ : Finset (st.BlowupVertex K → W)) x z = 0 := by
          simp [load]
        rw [hzero]
        exact mul_nonneg hε hdnonneg
  obtain ⟨G, hGcand, hGmax⟩ :=
    Finset.exists_max_image cand (fun G => G.card) ⟨∅, hempty⟩
  have hGgood : st.GoodRegistration B K rstar y ε G :=
    (Finset.mem_filter.mp hGcand).2
  refine ⟨G, hGgood, ?_⟩
  intro H hHgood hGH
  have hHcand : H ∈ cand := by
    refine Finset.mem_filter.mpr ⟨?_, hHgood⟩
    rw [Finset.mem_powerset]
    exact Finset.subset_univ H
  have hcardH : H.card ≤ G.card := hGmax H hHcand
  exact (Finset.eq_of_subset_of_card_le hGH hcardH).symm

lemma mem_of_insert_good {B : BipartiteHost W} {K : ℕ} {rstar : st.Root}
    {y : st.Inner} {ε : ℝ} {G : Finset (st.BlowupVertex K → W)}
    (hG : st.IsMaximalGood B K rstar y ε G)
    {φ : st.BlowupVertex K → W}
    (hins : st.GoodRegistration B K rstar y ε (insert φ G)) : φ ∈ G := by
  by_contra hnot
  have hsub : G ⊆ insert φ G := Finset.subset_insert _ _
  have hEq : insert φ G = G := hG.2 (insert φ G) hins hsub
  have hcard := congrArg Finset.card hEq
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

lemma refGroupsAt_card_le_degree (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (G : Finset (st.BlowupVertex K → W)) (x : W)
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G) :
    (st.refGroupsAt K rstar G x).card ≤ (nbrs B.G x).card := by
  classical
  let i0 : Fin K := ⟨0, hK⟩
  let f : (st.BlowupVertex K → W) → W := fun φ => φ (Sum.inr (i0, y))
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro φ hφ
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφ).1
    have hφx : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφ).2
    have hcopy := hvalid.1 φ hφG
    have hAdjBlow : (st.blowup K).Adj (Sum.inl rstar) (Sum.inr (i0, y)) := by
      exact hyadj
    have hAdj := hcopy.2.1 hAdjBlow
    rw [Finset.mem_coe]
    rw [mem_nbrs]
    change B.G.Adj x (φ (Sum.inr (i0, y)))
    rw [← hφx]
    exact hAdj
  · intro φ hφ ψ hψ hEq
    by_contra hne
    have hφG : φ ∈ G := (Finset.mem_filter.mp hφ).1
    have hψG : ψ ∈ G := (Finset.mem_filter.mp hψ).1
    have hφx : st.refImage K rstar φ = x := (Finset.mem_filter.mp hφ).2
    have hψx : st.refImage K rstar ψ = x := (Finset.mem_filter.mp hψ).2
    have hφedge : (x, φ (Sum.inr (i0, y))) ∈ st.groupRefEdges K rstar y φ := by
      apply Finset.mem_image.mpr
      refine ⟨i0, Finset.mem_univ _, ?_⟩
      change (st.refImage K rstar φ, φ (Sum.inr (i0, y))) =
        (x, φ (Sum.inr (i0, y)))
      rw [hφx]
    have hψedge : (x, φ (Sum.inr (i0, y))) ∈ st.groupRefEdges K rstar y ψ := by
      apply Finset.mem_image.mpr
      refine ⟨i0, Finset.mem_univ _, ?_⟩
      change (st.refImage K rstar ψ, ψ (Sum.inr (i0, y))) =
        (x, φ (Sum.inr (i0, y)))
      rw [hψx]
      have hEq' : φ (Sum.inr (i0, y)) = ψ (Sum.inr (i0, y)) := hEq
      rw [← hEq']
    have hdisj := hvalid.2 φ hφG ψ hψG hne
    exact (Finset.disjoint_left.mp hdisj) hφedge hψedge

lemma load_sum_eq (K : ℕ) (rstar : st.Root)
    (G : Finset (st.BlowupVertex K → W)) (x : W) :
    (∑ z : W, st.load K rstar G x z) =
      ∑ φ ∈ G, if st.refImage K rstar φ = x then
        K * (st.nonRefRoots K rstar φ).card else 0 := by
  classical
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  by_cases hx : st.refImage K rstar φ = x
  · rw [if_pos hx]
    have hsum : (∑ z : W,
        if st.refImage K rstar φ = x ∧ z ∈ st.nonRefRoots K rstar φ then K else 0)
        = ∑ z : W, if z ∈ st.nonRefRoots K rstar φ then K else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      simp [hx]
    rw [hsum]
    have hsum2 : (∑ z : W, if z ∈ st.nonRefRoots K rstar φ then K else 0)
        = K * (st.nonRefRoots K rstar φ).card := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, mul_comm]
    exact hsum2
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro z _
    simp [hx]

lemma load_sum_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (y : st.Inner)
    (G : Finset (st.BlowupVertex K → W)) (x : W) {κ : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    (∑ z : W, (st.load K rstar G x z : ℝ)) ≤
      κ * B.avgDegree * (K : ℝ) * (st.R.card : ℝ) := by
  classical
  have hnat : (∑ z : W, st.load K rstar G x z) ≤
      (st.refGroupsAt K rstar G x).card * K * st.R.card := by
    rw [st.load_sum_eq K rstar G x]
    have hfilter :
        (∑ φ ∈ G, if st.refImage K rstar φ = x then
          K * (st.nonRefRoots K rstar φ).card else 0) =
        ∑ φ ∈ st.refGroupsAt K rstar G x,
          K * (st.nonRefRoots K rstar φ).card := by
      rw [← Finset.sum_filter]
      rfl
    rw [hfilter]
    calc
      (∑ φ ∈ st.refGroupsAt K rstar G x,
          K * (st.nonRefRoots K rstar φ).card)
          ≤ ∑ φ ∈ st.refGroupsAt K rstar G x, K * st.R.card := by
            apply Finset.sum_le_sum
            intro φ _
            exact Nat.mul_le_mul_left K (st.card_nonRefRoots_le K rstar φ)
      _ = (st.refGroupsAt K rstar G x).card * (K * st.R.card) := by
            simp [Finset.sum_const]
      _ = (st.refGroupsAt K rstar G x).card * K * st.R.card := by
            rw [mul_assoc]
  have hnatR : (∑ z : W, (st.load K rstar G x z : ℝ)) ≤
      ((st.refGroupsAt K rstar G x).card : ℝ) * (K : ℝ) * (st.R.card : ℝ) := by
    rw [← Nat.cast_sum]
    have hrhs : (((st.refGroupsAt K rstar G x).card * K * st.R.card : ℕ) : ℝ) =
        ((st.refGroupsAt K rstar G x).card : ℝ) * (K : ℝ) * (st.R.card : ℝ) := by
      push_cast
      ring
    rw [← hrhs]
    exact_mod_cast hnat
  have hcard : (st.refGroupsAt K rstar G x).card ≤ (nbrs B.G x).card :=
    st.refGroupsAt_card_le_degree B K rstar y G x hK hyadj hvalid
  have hcardR : ((st.refGroupsAt K rstar G x).card : ℝ) ≤
      ((nbrs B.G x).card : ℝ) := by exact_mod_cast hcard
  have hdeg : ((nbrs B.G x).card : ℝ) ≤ κ * B.avgDegree := by
    have hbounds := B.nearRegular_degreeBounds hNr hn
    exact (hbounds x).2
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hR0 : (0 : ℝ) ≤ (st.R.card : ℝ) := by positivity
  have hstep1 : ((st.refGroupsAt K rstar G x).card : ℝ) * (K : ℝ) *
      (st.R.card : ℝ) ≤ ((nbrs B.G x).card : ℝ) * (K : ℝ) * (st.R.card : ℝ) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR hK0) hR0
  have hstep2 : ((nbrs B.G x).card : ℝ) * (K : ℝ) * (st.R.card : ℝ) ≤
      (κ * B.avgDegree) * (K : ℝ) * (st.R.card : ℝ) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdeg hK0) hR0
  calc
    (∑ z : W, (st.load K rstar G x z : ℝ))
        ≤ ((st.refGroupsAt K rstar G x).card : ℝ) * (K : ℝ) * (st.R.card : ℝ) :=
          hnatR
    _ ≤ ((nbrs B.G x).card : ℝ) * (K : ℝ) * (st.R.card : ℝ) := hstep1
    _ ≤ (κ * B.avgDegree) * (K : ℝ) * (st.R.card : ℝ) := hstep2
    _ = κ * B.avgDegree * (K : ℝ) * (st.R.card : ℝ) := by ring

lemma badRootSet_card_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (y : st.Inner)
    (G : Finset (st.BlowupVertex K → W)) (x : W) {κ ε : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hε : 0 < ε) (hd : 2 * (K : ℝ) ≤ ε * B.avgDegree) :
    ((st.badRootSet B K rstar ε G x).card : ℝ) ≤
      2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε := by
  classical
  let s := st.badRootSet B K rstar ε G x
  by_cases hs : s.Nonempty
  · have hE : 0 < ecard B.G := B.edge_pos_of_nearRegular hNr hn
    have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
    have hpoint : ∀ z ∈ s, (st.load K rstar G x z : ℝ) >
        ε * B.avgDegree / 2 := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      nlinarith
    have hsum_gt : (∑ z ∈ s, (ε * B.avgDegree / 2)) <
        ∑ z ∈ s, (st.load K rstar G x z : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hs (fun z hz => hpoint z hz)
    have hconst : (∑ z ∈ s, (ε * B.avgDegree / 2)) =
        (s.card : ℝ) * (ε * B.avgDegree / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum_gt
    have hsum_s_le_total : (∑ z ∈ s, (st.load K rstar G x z : ℝ)) ≤
        ∑ z : W, (st.load K rstar G x z : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_
      intro z _ _
      exact Nat.cast_nonneg _
    have htotal := st.load_sum_le B K rstar y G x hK hyadj hvalid hNr hn
    have hbound : (s.card : ℝ) * (ε * B.avgDegree / 2) <
        κ * B.avgDegree * (K : ℝ) * (st.R.card : ℝ) := by
      calc
        (s.card : ℝ) * (ε * B.avgDegree / 2)
            < ∑ z ∈ s, (st.load K rstar G x z : ℝ) := hsum_gt
        _ ≤ ∑ z : W, (st.load K rstar G x z : ℝ) := hsum_s_le_total
        _ ≤ κ * B.avgDegree * (K : ℝ) * (st.R.card : ℝ) := htotal
    have h2' : ((s.card : ℝ) * ε) * B.avgDegree <
        (2 * (κ * (K : ℝ) * (st.R.card : ℝ))) * B.avgDegree := by
      nlinarith [hbound]
    have h3 : (s.card : ℝ) * ε < 2 * (κ * (K : ℝ) * (st.R.card : ℝ)) :=
      lt_of_mul_lt_mul_right h2' (le_of_lt hdpos)
    have hfinal : (s.card : ℝ) < 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith [h3]
    exact le_of_lt hfinal
  · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hnum : 0 ≤ 2 * κ * (K : ℝ) * (st.R.card : ℝ) := by
      have hκ0 : 0 ≤ κ := le_of_lt hNr.1
      have hK0 : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      have hR0 : 0 ≤ (st.R.card : ℝ) := Nat.cast_nonneg _
      positivity
    have hR : 0 ≤ 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε :=
      div_nonneg hnum (le_of_lt hε)
    change ((s.card : ℝ) ≤ 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε)
    rw [hsempty]
    simpa using hR

/-- The conflict graph: an edge `xz` whenever one of the loads is nearly saturated. -/
noncomputable def conflictGraph (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) : SimpleGraph W where
  Adj x z := x ≠ z ∧
    (z ∈ st.badRootSet B K rstar ε G x ∨ x ∈ st.badRootSet B K rstar ε G z)
  symm := ⟨fun x z h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

lemma conflictGraph_edgeFinset_card_le (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) :
    (st.conflictGraph B K rstar ε G).edgeFinset.card ≤
      ∑ x : W, (st.badRootSet B K rstar ε G x).card := by
  classical
  let H := st.conflictGraph B K rstar ε G
  have hdeg_le : ∀ x : W, H.degree x ≤
      (st.badRootSet B K rstar ε G x).card +
        (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z)).card := by
    intro x
    have hsub : H.neighborFinset x ⊆
        (st.badRootSet B K rstar ε G x) ∪
          (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z)) := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rw [Finset.mem_union]
      rcases hz.2 with hzx | hxz
      · exact Or.inl hzx
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (st.badRootSet B K rstar ε G x)
      (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z))
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact hcard.trans hunion
  have hsum_le : ∑ x : W, H.degree x ≤
      ∑ x : W, ((st.badRootSet B K rstar ε G x).card +
        (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z)).card) :=
    Finset.sum_le_sum fun x _ => hdeg_le x
  have hS2 : (∑ x : W,
      (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z)).card) =
      ∑ z : W, (st.badRootSet B K rstar ε G z).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.card_filter]
    simp
  have hsum_bound : ∑ x : W, H.degree x ≤
      2 * ∑ x : W, (st.badRootSet B K rstar ε G x).card := by
    calc
      ∑ x : W, H.degree x
          ≤ ∑ x : W, ((st.badRootSet B K rstar ε G x).card +
              (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z)).card) := hsum_le
      _ = (∑ x : W, (st.badRootSet B K rstar ε G x).card) +
            (∑ x : W, (Finset.univ.filter (fun z => x ∈ st.badRootSet B K rstar ε G z)).card) :=
          Finset.sum_add_distrib
      _ = (∑ x : W, (st.badRootSet B K rstar ε G x).card) +
            (∑ z : W, (st.badRootSet B K rstar ε G z).card) := by rw [hS2]
      _ = 2 * (∑ x : W, (st.badRootSet B K rstar ε G x).card) := by ring
  have hdegree_sum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := H)
  have h2 : 2 * H.edgeFinset.card ≤
      2 * (∑ x : W, (st.badRootSet B K rstar ε G x).card) := by
    rw [← hdegree_sum]
    exact hsum_bound
  change H.edgeFinset.card ≤ ∑ x : W, (st.badRootSet B K rstar ε G x).card
  omega

/-- The oriented host edges whose tail has colour `c`. -/
noncomputable def orientedHostEdges (B : BipartiteHost W) (c : Bool) : Finset (W × W) :=
  Finset.univ.filter (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = c)

/-- The unordered pair underlying an oriented pair. -/
def sym2Pair (p : W × W) : Sym2 W := s(p.1, p.2)

lemma sym2Pair_injOn_oriented (B : BipartiteHost W) (c : Bool) :
    Set.InjOn sym2Pair (orientedHostEdges B c : Set (W × W)) := by
  classical
  intro p hp q hq hpq
  have hp' : B.G.Adj p.1 p.2 ∧ B.colour p.1 = c := by
    have hmem : p ∈ Finset.univ.filter
        (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = c) := by
      simpa [orientedHostEdges] using Finset.mem_coe.mp hp
    exact (Finset.mem_filter.mp hmem).2
  have hq' : B.G.Adj q.1 q.2 ∧ B.colour q.1 = c := by
    have hmem : q ∈ Finset.univ.filter
        (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = c) := by
      simpa [orientedHostEdges] using Finset.mem_coe.mp hq
    exact (Finset.mem_filter.mp hmem).2
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hcol : B.colour q.1 = B.colour q.2 := by
      calc
        B.colour q.1 = c := hq'.2
        _ = B.colour p.1 := hp'.2.symm
        _ = B.colour q.2 := by rw [h1]
    exact (B.proper hq'.1) hcol

/-- All reference edges of the groups in a registration. -/
noncomputable def registeredEdges (K : ℕ) (rstar : st.Root) (y : st.Inner)
    (G : Finset (st.BlowupVertex K → W)) : Finset (W × W) :=
  G.biUnion (fun φ => st.groupRefEdges K rstar y φ)

/-- The oriented host edges of the reference-root colour that are not registered. -/
noncomputable def unregisteredEdges (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (G : Finset (st.BlowupVertex K → W)) : Finset (W × W) :=
  orientedHostEdges B (st.colour rstar.1) \ st.registeredEdges K rstar y G

lemma groupRefEdges_subset_orientedHostEdges (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) {φ : st.BlowupVertex K → W}
    (hyadj : st.G.Adj rstar.1 y.1) (hcopy : st.IsClassCopy K B φ) :
    st.groupRefEdges K rstar y φ ⊆ orientedHostEdges B (st.colour rstar.1) := by
  classical
  intro p hp
  unfold groupRefEdges at hp
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  simp only [orientedHostEdges, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · have hAdjBlow : (st.blowup K).Adj (Sum.inl rstar) (Sum.inr (i, y)) := by
      exact hyadj
    exact hcopy.2.1 hAdjBlow
  · rw [hcopy.2.2 (Sum.inl rstar)]
    rfl

lemma registeredEdges_subset_orientedHostEdges (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (G : Finset (st.BlowupVertex K → W))
    (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G) :
    st.registeredEdges K rstar y G ⊆
      orientedHostEdges B (st.colour rstar.1) := by
  classical
  intro p hp
  rw [registeredEdges, Finset.mem_biUnion] at hp
  rcases hp with ⟨φ, hφG, hpφ⟩
  exact st.groupRefEdges_subset_orientedHostEdges B K rstar y hyadj
    (hvalid.1 φ hφG) hpφ

lemma registeredEdges_card (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (G : Finset (st.BlowupVertex K → W))
    (hvalid : st.RegistrationValid B K rstar y G) :
    (st.registeredEdges K rstar y G).card = G.card * K := by
  classical
  rw [registeredEdges]
  rw [Finset.card_biUnion]
  · have hsum : ∑ φ ∈ G, (st.groupRefEdges K rstar y φ).card = ∑ φ ∈ G, K := by
      apply Finset.sum_congr rfl
      intro φ hφ
      exact st.card_groupRefEdges K rstar y (hvalid.1 φ hφ).1
    rw [hsum]
    simp [Finset.sum_const, mul_comm]
  · intro φ hφ ψ hψ hne
    exact hvalid.2 φ hφ ψ hψ hne

lemma unregisteredEdges_card (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (G : Finset (st.BlowupVertex K → W))
    (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G) :
    (st.unregisteredEdges B K rstar y G).card =
      (orientedHostEdges B (st.colour rstar.1)).card -
        (st.registeredEdges K rstar y G).card := by
  classical
  unfold unregisteredEdges
  exact Finset.card_sdiff_of_subset
    (st.registeredEdges_subset_orientedHostEdges B K rstar y G hyadj hvalid)

/-- Vertices whose conflict degree is at most `L`. -/
noncomputable def conflictGoodVertices (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) : Finset W :=
  Finset.univ.filter (fun x : W => (st.conflictGraph B K rstar ε G).degree x ≤ L)

/-- The conflict graph after deleting the vertices of conflict degree greater than `L`. -/
noncomputable def prunedConflictGraph (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) : SimpleGraph W where
  Adj x z := x ∈ st.conflictGoodVertices B K rstar ε G L ∧
    z ∈ st.conflictGoodVertices B K rstar ε G L ∧
    (st.conflictGraph B K rstar ε G).Adj x z
  symm := ⟨fun x z h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun x h => h.2.2.ne rfl⟩

lemma prunedConflictGraph_degree_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) (x : W) :
    (st.prunedConflictGraph B K rstar ε G L).degree x ≤ L := by
  classical
  let H := st.conflictGraph B K rstar ε G
  let H' := st.prunedConflictGraph B K rstar ε G L
  let S := st.conflictGoodVertices B K rstar ε G L
  change H'.degree x ≤ L
  by_cases hx : x ∈ S
  · have hsub : H'.neighborFinset x ⊆ H.neighborFinset x := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rw [SimpleGraph.mem_neighborFinset]
      exact hz.2.2
    have hdeg : H'.degree x ≤ H.degree x := by
      calc
        H'.degree x = (H'.neighborFinset x).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ (H.neighborFinset x).card := Finset.card_le_card hsub
        _ = H.degree x := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
    have hxle : H.degree x ≤ L := (Finset.mem_filter.mp hx).2
    exact hdeg.trans hxle
  · have hneigh : H'.neighborFinset x = ∅ := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      constructor
      · intro hz
        exact (hx hz.1).elim
      · intro hz
        simp at hz
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    simp [hneigh]

lemma unregisteredEdges_subset_orientedHostEdges (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (G : Finset (st.BlowupVertex K → W)) :
    st.unregisteredEdges B K rstar y G ⊆
      orientedHostEdges B (st.colour rstar.1) := by
  intro p hp
  exact (Finset.mem_sdiff.mp hp).1

/-- The unregistered edges with both endpoints in `S0` and not conflict-adjacent. -/
noncomputable def goodUnregisteredEdges (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    Finset (W × W) :=
  (st.unregisteredEdges B K rstar y G).filter (fun p =>
    p.1 ∈ st.conflictGoodVertices B K rstar ε G L ∧
    p.2 ∈ st.conflictGoodVertices B K rstar ε G L ∧
    ¬ (st.conflictGraph B K rstar ε G).Adj p.1 p.2)

/-- The unordered good unregistered edges. -/
noncomputable def goodUnregisteredPairs (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    Finset (Sym2 W) :=
  (st.goodUnregisteredEdges B K rstar y ε G L).image sym2Pair

lemma goodUnregisteredEdges_subset_unregistered (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    st.goodUnregisteredEdges B K rstar y ε G L ⊆
      st.unregisteredEdges B K rstar y G := by
  exact Finset.filter_subset _ _

lemma goodUnregisteredEdges_subset_oriented (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    st.goodUnregisteredEdges B K rstar y ε G L ⊆
      orientedHostEdges B (st.colour rstar.1) :=
  (st.goodUnregisteredEdges_subset_unregistered B K rstar y ε G L).trans
    (st.unregisteredEdges_subset_orientedHostEdges B K rstar y G)

lemma goodUnregisteredPairs_card (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    (st.goodUnregisteredPairs B K rstar y ε G L).card =
      (st.goodUnregisteredEdges B K rstar y ε G L).card := by
  classical
  rw [goodUnregisteredPairs]
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq hpq
  exact sym2Pair_injOn_oriented B (st.colour rstar.1)
    (st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L hp)
    (st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L hq) hpq

lemma exists_independent_retained_edges (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    ∃ (S : Finset W) (Eret : Finset (W × W)),
      (∀ x ∈ S, ∀ z ∈ S,
        x ∈ st.conflictGoodVertices B K rstar ε G L →
        z ∈ st.conflictGoodVertices B K rstar ε G L →
        ¬ (st.conflictGraph B K rstar ε G).Adj x z) ∧
      Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L ∧
      (∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S) ∧
      (st.goodUnregisteredEdges B K rstar y ε G L).card ≤
        Eret.card * 2 ^ (2 * L + 2) := by
  classical
  let H := st.conflictGraph B K rstar ε G
  let H' := st.prunedConflictGraph B K rstar ε G L
  let S0 := st.conflictGoodVertices B K rstar ε G L
  let E2 := st.goodUnregisteredEdges B K rstar y ε G L
  let E := st.goodUnregisteredPairs B K rstar y ε G L
  have hL : ∀ x : W, (nbrs H' x).card ≤ L := by
    intro x
    have hdeg := st.prunedConflictGraph_degree_le B K rstar ε G L x
    rw [nbrs_card_eq_degree]
    exact hdeg
  have hE : ∀ e ∈ E, e.toFinset.card = 2 ∧
      ∀ x ∈ e.toFinset, ∀ z ∈ e.toFinset, x ≠ z → ¬ H'.Adj x z := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hpE2, rfl⟩
    have hpdata := Finset.mem_filter.mp hpE2
    have hpUnreg : p ∈ st.unregisteredEdges B K rstar y G := hpdata.1
    have hpGood : p.1 ∈ S0 ∧ p.2 ∈ S0 ∧ ¬ H.Adj p.1 p.2 := hpdata.2
    have hpOrient : p ∈ orientedHostEdges B (st.colour rstar.1) :=
      (Finset.mem_sdiff.mp hpUnreg).1
    have hpAdj : B.G.Adj p.1 p.2 := by
      have hmem : p ∈ Finset.univ.filter
          (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = st.colour rstar.1) := by
        simpa [orientedHostEdges] using hpOrient
      exact (Finset.mem_filter.mp hmem).2.1
    have hpne : p.1 ≠ p.2 := hpAdj.ne
    have hnotAdj : ¬ H.Adj p.1 p.2 := hpGood.2.2
    have hcard : (sym2Pair p).toFinset.card = 2 := by
      have hset : (sym2Pair p).toFinset = {p.1, p.2} := by
        ext x
        simp [sym2Pair, Sym2.mem_toFinset, Sym2.mem_iff]
      rw [hset]
      exact Finset.card_pair hpne
    refine ⟨hcard, ?_⟩
    intro x hx z hz hxz hAdj
    have hx' : x = p.1 ∨ x = p.2 := by
      simpa [sym2Pair, Sym2.mem_toFinset, Sym2.mem_iff] using hx
    have hz' : z = p.1 ∨ z = p.2 := by
      simpa [sym2Pair, Sym2.mem_toFinset, Sym2.mem_iff] using hz
    rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl
    · exact hxz rfl
    · exact hnotAdj hAdj.2.2
    · exact hnotAdj hAdj.symm.2.2
    · exact hxz rfl
  obtain ⟨S, hSind, hSbound⟩ := exists_independent_retaining H' E L hL hE
  let Eret : Finset (W × W) := E2.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  refine ⟨S, Eret, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz hx0 hz0 hAdj
    exact hSind x hx z hz ⟨hx0, hz0, hAdj⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · have himage : Eret.image sym2Pair = E.filter (fun e => e.toFinset ⊆ S) := by
      have hE_eq : E = E2.image sym2Pair := rfl
      rw [hE_eq]
      ext e
      rw [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, hpEret, rfl⟩
        have hpE2 : p ∈ E2 := (Finset.mem_filter.mp hpEret).1
        have hpS := (Finset.mem_filter.mp hpEret).2
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_image]
          exact ⟨p, hpE2, rfl⟩
        · intro x hx
          have hx' : x = p.1 ∨ x = p.2 := by
            simpa [sym2Pair, Sym2.mem_toFinset, Sym2.mem_iff] using hx
          rcases hx' with rfl | rfl
          · exact hpS.1
          · exact hpS.2
      · rintro ⟨heE, heS⟩
        rw [Finset.mem_image] at heE
        rcases heE with ⟨p, hpE2, hpe⟩
        refine ⟨p, ?_, hpe⟩
        simp only [Eret, Finset.mem_filter]
        refine ⟨hpE2, ?_⟩
        constructor
        · apply heS
          rw [← hpe, sym2Pair]
          simp [Sym2.mem_toFinset, Sym2.mem_iff]
        · apply heS
          rw [← hpe, sym2Pair]
          simp [Sym2.mem_toFinset, Sym2.mem_iff]
    have hEret_card : Eret.card = (E.filter (fun e => e.toFinset ⊆ S)).card := by
      rw [← himage]
      have hsub : Eret ⊆ orientedHostEdges B (st.colour rstar.1) := by
        intro p hp
        have hpE2 : p ∈ E2 := (Finset.mem_filter.mp hp).1
        exact st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L hpE2
      have hinj : Set.InjOn sym2Pair (Eret : Set (W × W)) := by
        intro p hp q hq hpq
        exact sym2Pair_injOn_oriented B (st.colour rstar.1) (hsub hp) (hsub hq) hpq
      exact (Finset.card_image_of_injOn hinj).symm
    have hEcard : E.card = E2.card := st.goodUnregisteredPairs_card B K rstar y ε G L
    have hbound : E2.card ≤ Eret.card * 2 ^ (2 * L + 2) := by
      have h := hSbound
      rw [hEcard] at h
      rw [← hEret_card] at h
      exact h
    exact hbound

lemma incident_oriented_card_le_degree (B : BipartiteHost W) (c : Bool)
    {E : Finset (W × W)} (hE : E ⊆ orientedHostEdges B c) (x : W) :
    (E.filter (fun p : W × W => p.1 = x ∨ p.2 = x)).card ≤ (nbrs B.G x).card := by
  classical
  let f : W × W → W := fun p => if p.1 = x then p.2 else p.1
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hpF : p ∈ E.filter (fun p : W × W => p.1 = x ∨ p.2 = x) :=
      Finset.mem_coe.mp hp
    rw [Finset.mem_filter] at hpF
    rw [Finset.mem_coe, mem_nbrs]
    have hmem : p ∈ Finset.univ.filter
        (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = c) := by
      simpa [orientedHostEdges] using hE hpF.1
    have hadj : B.G.Adj p.1 p.2 := (Finset.mem_filter.mp hmem).2.1
    by_cases hpx : p.1 = x
    · simp [f, hpx]
      simpa [hpx] using hadj
    · have hpx2 : p.2 = x := by
        rcases hpF.2 with h | h
        · exact (hpx h).elim
        · exact h
      simp [f, hpx, hpx2]
      have : B.G.Adj p.1 x := by simpa [hpx2] using hadj
      exact this.symm
  · intro p hp q hq hpq
    have hpF : p ∈ E.filter (fun p : W × W => p.1 = x ∨ p.2 = x) :=
      Finset.mem_coe.mp hp
    have hqF : q ∈ E.filter (fun q : W × W => q.1 = x ∨ q.2 = x) :=
      Finset.mem_coe.mp hq
    have hpE : p ∈ orientedHostEdges B c := hE (Finset.mem_filter.mp hpF).1
    have hqE : q ∈ orientedHostEdges B c := hE (Finset.mem_filter.mp hqF).1
    have hp_in : p.1 = x ∨ p.2 = x := (Finset.mem_filter.mp hpF).2
    have hq_in : q.1 = x ∨ q.2 = x := (Finset.mem_filter.mp hqF).2
    have hsp : sym2Pair p = s(x, f p) := by
      by_cases hpx : p.1 = x
      · simp [sym2Pair, f, hpx]
      · have hpx2 : p.2 = x := hp_in.resolve_left hpx
        have hf : f p = p.1 := by simp [f, hpx]
        rw [hf]
        change s(p.1, p.2) = s(x, p.1)
        rw [hpx2, Sym2.eq_swap]
    have hsq : sym2Pair q = s(x, f q) := by
      by_cases hqx : q.1 = x
      · simp [sym2Pair, f, hqx]
      · have hqx2 : q.2 = x := hq_in.resolve_left hqx
        have hf : f q = q.1 := by simp [f, hqx]
        rw [hf]
        change s(q.1, q.2) = s(x, q.1)
        rw [hqx2, Sym2.eq_swap]
    have hsym : sym2Pair p = sym2Pair q := by
      rw [hsp, hsq, hpq]
    exact sym2Pair_injOn_oriented B c (Finset.mem_coe.mpr hpE)
      (Finset.mem_coe.mpr hqE) hsym

lemma filter_endpoint_high_card_le (B : BipartiteHost W) (c : Bool)
    {E : Finset (W × W)} (hE : E ⊆ orientedHostEdges B c) (high : Finset W) :
    (E.filter (fun p : W × W => p.1 ∈ high ∨ p.2 ∈ high)).card ≤
      ∑ x ∈ high, (nbrs B.G x).card := by
  classical
  let Ebad := E.filter (fun p : W × W => p.1 ∈ high ∨ p.2 ∈ high)
  change Ebad.card ≤ ∑ x ∈ high, (nbrs B.G x).card
  have hsub : Ebad ⊆ high.biUnion
      (fun x => E.filter (fun p : W × W => p.1 = x ∨ p.2 = x)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_biUnion]
    rcases hp.2 with h1 | h2
    · exact ⟨p.1, h1, Finset.mem_filter.mpr ⟨hp.1, Or.inl rfl⟩⟩
    · exact ⟨p.2, h2, Finset.mem_filter.mpr ⟨hp.1, Or.inr rfl⟩⟩
  have hcard_le : Ebad.card ≤
      (high.biUnion (fun x => E.filter (fun p : W × W => p.1 = x ∨ p.2 = x))).card :=
    Finset.card_le_card hsub
  have hbiUnion_le : (high.biUnion
      (fun x => E.filter (fun p : W × W => p.1 = x ∨ p.2 = x))).card ≤
      ∑ x ∈ high, (E.filter (fun p : W × W => p.1 = x ∨ p.2 = x)).card :=
    Finset.card_biUnion_le
  calc
    Ebad.card ≤ (high.biUnion
        (fun x => E.filter (fun p : W × W => p.1 = x ∨ p.2 = x))).card := hcard_le
    _ ≤ ∑ x ∈ high, (E.filter (fun p : W × W => p.1 = x ∨ p.2 = x)).card := hbiUnion_le
    _ ≤ ∑ x ∈ high, (nbrs B.G x).card := by
      apply Finset.sum_le_sum
      intro x _
      exact incident_oriented_card_le_degree B c hE x

/-- Vertices whose conflict degree is greater than `L`. -/
noncomputable def highConflictVertices (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) : Finset W :=
  Finset.univ.filter (fun x : W => L < (st.conflictGraph B K rstar ε G).degree x)

lemma mem_conflictGoodVertices_iff_not_high (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) (x : W) :
    x ∈ st.conflictGoodVertices B K rstar ε G L ↔
      x ∉ st.highConflictVertices B K rstar ε G L := by
  classical
  simp [conflictGoodVertices, highConflictVertices, Nat.not_le]

lemma conflictEdges_card_le (B : BipartiteHost W) (c : Bool) (H : SimpleGraph W)
    {E : Finset (W × W)} (hE : E ⊆ orientedHostEdges B c)
    (hconf : ∀ p ∈ E, H.Adj p.1 p.2) :
    E.card ≤ H.edgeFinset.card := by
  classical
  have hinj : Set.InjOn sym2Pair (E : Set (W × W)) := by
    intro p hp q hq hpq
    have hpE : p ∈ orientedHostEdges B c := hE (Finset.mem_coe.mp hp)
    have hqE : q ∈ orientedHostEdges B c := hE (Finset.mem_coe.mp hq)
    exact sym2Pair_injOn_oriented B c (Finset.mem_coe.mpr hpE)
      (Finset.mem_coe.mpr hqE) hpq
  have hsub : E.image sym2Pair ⊆ H.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    have hadj : H.Adj p.1 p.2 := hconf p hp
    have hmem : sym2Pair p ∈ H.edgeSet := by
      change s(p.1, p.2) ∈ H.edgeSet
      exact (SimpleGraph.mem_edgeSet (G := H)).mpr hadj
    exact SimpleGraph.mem_edgeFinset.mpr hmem
  calc
    E.card = (E.image sym2Pair).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card hsub

lemma unregistered_card_le_good_add_losses (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    (st.unregisteredEdges B K rstar y G).card ≤
      (st.goodUnregisteredEdges B K rstar y ε G L).card +
        (st.conflictGraph B K rstar ε G).edgeFinset.card +
        ∑ x ∈ st.highConflictVertices B K rstar ε G L, (nbrs B.G x).card := by
  classical
  let H := st.conflictGraph B K rstar ε G
  let E := st.unregisteredEdges B K rstar y G
  let S0 := st.conflictGoodVertices B K rstar ε G L
  let high := st.highConflictVertices B K rstar ε G L
  let E1 := E.filter (fun p : W × W => p.1 ∈ S0 ∧ p.2 ∈ S0)
  let Ebad := E.filter (fun p : W × W => ¬ (p.1 ∈ S0 ∧ p.2 ∈ S0))
  let Econf := E1.filter (fun p : W × W => H.Adj p.1 p.2)
  let E2 := E1.filter (fun p : W × W => ¬ H.Adj p.1 p.2)
  change E.card ≤ (st.goodUnregisteredEdges B K rstar y ε G L).card +
    H.edgeFinset.card + ∑ x ∈ high, (nbrs B.G x).card
  have hE2_eq : E2 = st.goodUnregisteredEdges B K rstar y ε G L := by
    ext p
    simp only [E2, E1, E, S0, goodUnregisteredEdges, Finset.mem_filter]
    tauto
  have hEbad_eq : Ebad = E.filter (fun p : W × W => p.1 ∈ high ∨ p.2 ∈ high) := by
    ext p
    simp only [Ebad, Finset.mem_filter]
    have h1 : p.1 ∈ S0 ↔ p.1 ∉ high :=
      st.mem_conflictGoodVertices_iff_not_high B K rstar ε G L p.1
    have h2 : p.2 ∈ S0 ↔ p.2 ∉ high :=
      st.mem_conflictGoodVertices_iff_not_high B K rstar ε G L p.2
    rw [h1, h2]
    tauto
  have hCARD1 : E1.card + Ebad.card = E.card := by
    simpa [E1, Ebad] using (Finset.card_filter_add_card_filter_not
      (s := E) (p := fun p : W × W => p.1 ∈ S0 ∧ p.2 ∈ S0))
  have hCARD2 : E2.card + Econf.card = E1.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := E1) (p := fun p : W × W => H.Adj p.1 p.2)
    simpa [E2, Econf, add_comm] using h
  have hEconf_le : Econf.card ≤ H.edgeFinset.card := by
    have hEconf_sub : Econf ⊆ orientedHostEdges B (st.colour rstar.1) := by
      intro p hp
      have hpE1 : p ∈ E1 := (Finset.mem_filter.mp hp).1
      have hpE : p ∈ E := (Finset.mem_filter.mp hpE1).1
      exact (Finset.mem_sdiff.mp hpE).1
    exact conflictEdges_card_le B (st.colour rstar.1) H hEconf_sub
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hEbad_le : Ebad.card ≤ ∑ x ∈ high, (nbrs B.G x).card := by
    rw [hEbad_eq]
    exact filter_endpoint_high_card_le B (st.colour rstar.1)
      (st.unregisteredEdges_subset_orientedHostEdges B K rstar y G) high
  have hE1_le : E1.card ≤
      (st.goodUnregisteredEdges B K rstar y ε G L).card + H.edgeFinset.card := by
    rw [← hCARD2, hE2_eq]
    exact Nat.add_le_add_left hEconf_le _
  have hstep1 : E1.card + Ebad.card ≤
      ((st.goodUnregisteredEdges B K rstar y ε G L).card + H.edgeFinset.card) +
        Ebad.card :=
    Nat.add_le_add_right hE1_le _
  have hstep2 : ((st.goodUnregisteredEdges B K rstar y ε G L).card +
        H.edgeFinset.card) + Ebad.card ≤
      ((st.goodUnregisteredEdges B K rstar y ε G L).card + H.edgeFinset.card) +
        ∑ x ∈ high, (nbrs B.G x).card :=
    Nat.add_le_add_left hEbad_le _
  have hfinal : E.card ≤
      (st.goodUnregisteredEdges B K rstar y ε G L).card + H.edgeFinset.card +
        ∑ x ∈ high, (nbrs B.G x).card := by
    rw [← hCARD1]
    exact hstep1.trans hstep2
  exact hfinal

lemma sum_degree_high_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) {κ : ℝ}
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    (∑ x ∈ st.highConflictVertices B K rstar ε G L, ((nbrs B.G x).card : ℝ)) ≤
      (st.highConflictVertices B K rstar ε G L).card * (κ * B.avgDegree) := by
  classical
  let high := st.highConflictVertices B K rstar ε G L
  change (∑ x ∈ high, ((nbrs B.G x).card : ℝ)) ≤
    (high.card : ℝ) * (κ * B.avgDegree)
  have hbounds := B.nearRegular_degreeBounds hNr hn
  calc
    (∑ x ∈ high, ((nbrs B.G x).card : ℝ))
        ≤ ∑ x ∈ high, (κ * B.avgDegree) := by
          apply Finset.sum_le_sum
          intro x _
          exact (hbounds x).2
    _ = (high.card : ℝ) * (κ * B.avgDegree) := by
          rw [Finset.sum_const, nsmul_eq_mul]

lemma unregistered_card_le_good_add_losses_real (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) {κ : ℝ}
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    ((st.unregisteredEdges B K rstar y G).card : ℝ) ≤
      ((st.goodUnregisteredEdges B K rstar y ε G L).card : ℝ) +
        ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) +
        ((st.highConflictVertices B K rstar ε G L).card : ℝ) *
          (κ * B.avgDegree) := by
  classical
  have hnat := st.unregistered_card_le_good_add_losses B K rstar y ε G L
  have hnatR : ((st.unregisteredEdges B K rstar y G).card : ℝ) ≤
      ((st.goodUnregisteredEdges B K rstar y ε G L).card : ℝ) +
        ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) +
        (∑ x ∈ st.highConflictVertices B K rstar ε G L, ((nbrs B.G x).card : ℝ)) := by
    exact_mod_cast hnat
  have hsum := st.sum_degree_high_le B K rstar ε G L hNr hn
  calc
    ((st.unregisteredEdges B K rstar y G).card : ℝ)
        ≤ ((st.goodUnregisteredEdges B K rstar y ε G L).card : ℝ) +
            ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) +
            (∑ x ∈ st.highConflictVertices B K rstar ε G L, ((nbrs B.G x).card : ℝ)) :=
          hnatR
    _ ≤ ((st.goodUnregisteredEdges B K rstar y ε G L).card : ℝ) +
            ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) +
            ((st.highConflictVertices B K rstar ε G L).card : ℝ) *
              (κ * B.avgDegree) := by
          exact add_le_add_right hsum _

/-- The vertices in `S` that are also good. -/
noncomputable def retainedVertices (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) (S : Finset W) : Finset W :=
  S.filter (fun x => x ∈ st.conflictGoodVertices B K rstar ε G L)

/-- The retained host graph on the vertices in `S` that are also good. -/
noncomputable def retainedGraph (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L) :
    SimpleGraph ↥(st.retainedVertices B K rstar ε G L S) where
  Adj x z := (x.1, z.1) ∈ Eret ∨ (z.1, x.1) ∈ Eret
  symm := ⟨fun x z h => h.symm⟩
  loopless := ⟨fun x h => by
    have hmem : (x.1, x.1) ∈ Eret := by
      rcases h with h | h
      · exact h
      · exact h
    have hEret_or : Eret ⊆ orientedHostEdges B (st.colour rstar.1) :=
      hEret_sub.trans (st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L)
    have hor : (x.1, x.1) ∈ orientedHostEdges B (st.colour rstar.1) := hEret_or hmem
    have hmemF : (x.1, x.1) ∈ Finset.univ.filter
        (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = st.colour rstar.1) := by
      simpa [orientedHostEdges] using hor
    exact (Finset.mem_filter.mp hmemF).2.1.ne rfl⟩

lemma retainedGraph_adj_imp_hostAdj (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    {x z : ↥(st.retainedVertices B K rstar ε G L S)}
    (h : (st.retainedGraph B K rstar y ε G L S Eret hEret_sub).Adj x z) :
    B.G.Adj x.1 z.1 := by
  classical
  have hEret_or : Eret ⊆ orientedHostEdges B (st.colour rstar.1) :=
    hEret_sub.trans (st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L)
  rcases h with h | h
  · have hor : (x.1, z.1) ∈ orientedHostEdges B (st.colour rstar.1) := hEret_or h
    have hmemF : (x.1, z.1) ∈ Finset.univ.filter
        (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = st.colour rstar.1) := by
      simpa [orientedHostEdges] using hor
    exact (Finset.mem_filter.mp hmemF).2.1
  · have hor : (z.1, x.1) ∈ orientedHostEdges B (st.colour rstar.1) := hEret_or h
    have hmemF : (z.1, x.1) ∈ Finset.univ.filter
        (fun p : W × W => B.G.Adj p.1 p.2 ∧ B.colour p.1 = st.colour rstar.1) := by
      simpa [orientedHostEdges] using hor
    exact ((Finset.mem_filter.mp hmemF).2.1).symm

noncomputable def retainedHost (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L) :
    BipartiteHost ↥(st.retainedVertices B K rstar ε G L S) where
  G := st.retainedGraph B K rstar y ε G L S Eret hEret_sub
  colour := fun x => B.colour x.1
  proper := by
    intro x z h
    exact B.proper (st.retainedGraph_adj_imp_hostAdj B K rstar y ε G L S Eret hEret_sub h)

lemma mem_retainedVertex_of_mem_Eret (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    {p : W × W} (hp : p ∈ Eret) (hpS : p.1 ∈ S ∧ p.2 ∈ S) :
    p.1 ∈ st.retainedVertices B K rstar ε G L S ∧
      p.2 ∈ st.retainedVertices B K rstar ε G L S := by
  classical
  have hpGood := hEret_sub hp
  have hpS0 := (Finset.mem_filter.mp hpGood).2
  rcases hpS0 with ⟨h1, h2, _⟩
  constructor
  · rw [retainedVertices, Finset.mem_filter]
    exact ⟨hpS.1, h1⟩
  · rw [retainedVertices, Finset.mem_filter]
    exact ⟨hpS.2, h2⟩

/-- The induced sub-host on a vertex subset. -/
noncomputable def prunedHost {X : Type*} [Fintype X] [DecidableEq X]
    (Br : BipartiteHost X) (T : Finset X) : BipartiteHost ↥T where
  G := Br.G.induce (T : Set X)
  colour := fun x => Br.colour x.1
  proper := by
    intro x y h
    exact Br.proper h

lemma copy_in_prunedHost (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (hyadj : st.G.Adj rstar.1 y.1)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    (φ' : st.BlowupVertex K → ↥T)
    (hcopy : st.IsClassCopy K
      (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T) φ')
    (φ : st.BlowupVertex K → W) (hφ : φ = fun x => (φ' x).1.1) :
    st.IsClassCopy K B φ ∧
      st.groupRefEdges K rstar y φ ⊆ Eret ∧
      (∀ x, φ x ∈ st.retainedVertices B K rstar ε G L S) := by
  classical
  subst φ
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let Bpr := prunedHost Br T
  have hcopy' : st.IsClassCopy K Bpr φ' := hcopy
  have hinj : Function.Injective (fun x => (φ' x).1.1) := by
    intro a b hab
    apply hcopy'.1
    exact Subtype.ext (Subtype.ext hab)
  have hadj : ∀ {a b}, (st.blowup K).Adj a b →
      B.G.Adj ((φ' a).1.1) ((φ' b).1.1) := by
    intro a b hab
    have hAdjBpr : Bpr.G.Adj (φ' a) (φ' b) := hcopy'.2.1 hab
    have hAdjBr : Br.G.Adj (φ' a).1 (φ' b).1 := hAdjBpr
    change (st.retainedGraph B K rstar y ε G L S Eret hEret_sub).Adj
      (φ' a).1 (φ' b).1 at hAdjBr
    exact st.retainedGraph_adj_imp_hostAdj B K rstar y ε G L S Eret hEret_sub hAdjBr
  have hcol : ∀ a, B.colour ((φ' a).1.1) = st.blowupColour K a := by
    intro a
    have h := hcopy'.2.2 a
    simpa [Bpr, prunedHost, Br, retainedHost] using h
  have hIsCopy : st.IsClassCopy K B (fun x => (φ' x).1.1) := ⟨hinj, hadj, hcol⟩
  refine ⟨hIsCopy, ?_, ?_⟩
  · intro p hp
    unfold groupRefEdges at hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    have hAdjBlow : (st.blowup K).Adj (Sum.inl rstar) (Sum.inr (i, y)) := hyadj
    have hAdjBpr : Bpr.G.Adj (φ' (Sum.inl rstar)) (φ' (Sum.inr (i, y))) :=
      hcopy'.2.1 hAdjBlow
    have hAdjBr : Br.G.Adj (φ' (Sum.inl rstar)).1 (φ' (Sum.inr (i, y))).1 := hAdjBpr
    have hdisj : ((φ' (Sum.inl rstar)).1.1, (φ' (Sum.inr (i, y))).1.1) ∈ Eret ∨
        ((φ' (Sum.inr (i, y))).1.1, (φ' (Sum.inl rstar)).1.1) ∈ Eret := by
      dsimp [Br, retainedHost, retainedGraph] at hAdjBr
      exact hAdjBr
    rcases hdisj with h | h
    · exact h
    · exfalso
      have hEret_or : Eret ⊆ orientedHostEdges B (st.colour rstar.1) :=
        hEret_sub.trans (st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L)
      have hor : ((φ' (Sum.inr (i, y))).1.1, (φ' (Sum.inl rstar)).1.1) ∈
          orientedHostEdges B (st.colour rstar.1) := hEret_or h
      have hmemF : ((φ' (Sum.inr (i, y))).1.1, (φ' (Sum.inl rstar)).1.1) ∈
          Finset.univ.filter (fun p : W × W =>
            B.G.Adj p.1 p.2 ∧ B.colour p.1 = st.colour rstar.1) := by
        simpa [orientedHostEdges] using hor
      have hcolB : B.colour ((φ' (Sum.inr (i, y))).1.1) = st.colour rstar.1 :=
        (Finset.mem_filter.mp hmemF).2.2
      have hcolRef : B.colour ((φ' (Sum.inl rstar)).1.1) = st.colour rstar.1 := by
        have h := hcol (Sum.inl rstar)
        simpa [LeafRootedTree.blowupColour] using h
      have hAdjB : B.G.Adj ((φ' (Sum.inl rstar)).1.1)
          ((φ' (Sum.inr (i, y))).1.1) := hadj hAdjBlow
      have hcolEq : B.colour ((φ' (Sum.inl rstar)).1.1) =
          B.colour ((φ' (Sum.inr (i, y))).1.1) := by
        rw [hcolRef, hcolB]
      exact (B.proper hAdjB) hcolEq
  · intro x
    exact (φ' x).1.2

lemma load_insert (K : ℕ) (rstar : st.Root)
    (G : Finset (st.BlowupVertex K → W)) (φ : st.BlowupVertex K → W)
    (hφ : φ ∉ G) (x z : W) :
    st.load K rstar (insert φ G) x z =
      st.load K rstar G x z +
        (if st.refImage K rstar φ = x ∧ z ∈ st.nonRefRoots K rstar φ then K else 0) := by
  classical
  unfold load
  rw [Finset.sum_insert hφ]
  rw [add_comm]

lemma registeredEdges_disjoint_unregistered (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (G : Finset (st.BlowupVertex K → W)) :
    Disjoint (st.registeredEdges K rstar y G) (st.unregisteredEdges B K rstar y G) := by
  classical
  rw [unregisteredEdges]
  exact Finset.disjoint_sdiff

lemma groupRefEdges_disjoint_registered (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (Eret : Finset (W × W)) (φ : st.BlowupVertex K → W)
    (hRef : st.groupRefEdges K rstar y φ ⊆ Eret)
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L) :
    Disjoint (st.groupRefEdges K rstar y φ) (st.registeredEdges K rstar y G) := by
  classical
  have hsub : st.groupRefEdges K rstar y φ ⊆ st.unregisteredEdges B K rstar y G :=
    hRef.trans (hEret_sub.trans (st.goodUnregisteredEdges_subset_unregistered B K rstar y ε G L))
  exact Disjoint.mono_left hsub
    (st.registeredEdges_disjoint_unregistered B K rstar y G).symm

lemma groupRefEdges_disjoint_of_mem (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (Eret : Finset (W × W)) (φ : st.BlowupVertex K → W)
    (hRef : st.groupRefEdges K rstar y φ ⊆ Eret)
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    {ψ : st.BlowupVertex K → W} (hψ : ψ ∈ G) :
    Disjoint (st.groupRefEdges K rstar y φ) (st.groupRefEdges K rstar y ψ) := by
  classical
  have hdisj := st.groupRefEdges_disjoint_registered B K rstar y ε G L Eret φ hRef hEret_sub
  have hsub : st.groupRefEdges K rstar y ψ ⊆ st.registeredEdges K rstar y G := by
    intro p hp
    unfold registeredEdges
    exact Finset.mem_biUnion.mpr ⟨ψ, hψ, hp⟩
  exact Disjoint.mono_right hsub hdisj

lemma group_not_mem_of_refEdges_Eret (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (Eret : Finset (W × W)) (φ : st.BlowupVertex K → W)
    (hK : 0 < K) (hRef : st.groupRefEdges K rstar y φ ⊆ Eret)
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L) :
    φ ∉ G := by
  classical
  intro hφG
  let i0 : Fin K := ⟨0, hK⟩
  let e0 : W × W := (st.refImage K rstar φ, φ (Sum.inr (i0, y)))
  have hmem_ref : e0 ∈ st.groupRefEdges K rstar y φ := by
    unfold groupRefEdges
    apply Finset.mem_image.mpr
    refine ⟨i0, Finset.mem_univ _, ?_⟩
    rfl
  have hmem_Eret : e0 ∈ Eret := hRef hmem_ref
  have hmem_unreg : e0 ∈ st.unregisteredEdges B K rstar y G :=
    st.goodUnregisteredEdges_subset_unregistered B K rstar y ε G L (hEret_sub hmem_Eret)
  have hmem_reg : e0 ∈ st.registeredEdges K rstar y G := by
    unfold registeredEdges
    exact Finset.mem_biUnion.mpr ⟨φ, hφG, hmem_ref⟩
  exact (Finset.disjoint_left.mp
    (st.registeredEdges_disjoint_unregistered B K rstar y G)) hmem_reg hmem_unreg

lemma nonRefRoots_avoid_bad (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (φ : st.BlowupVertex K → W)
    (hIsCopy : st.IsClassCopy K B φ)
    (hVert : ∀ x, φ x ∈ st.retainedVertices B K rstar ε G L S)
    (hSind : ∀ x ∈ S, ∀ z ∈ S,
      x ∈ st.conflictGoodVertices B K rstar ε G L →
      z ∈ st.conflictGoodVertices B K rstar ε G L →
      ¬ (st.conflictGraph B K rstar ε G).Adj x z)
    {z : W} (hz : z ∈ st.nonRefRoots K rstar φ) :
    z ∉ st.badRootSet B K rstar ε G (st.refImage K rstar φ) := by
  classical
  let H := st.conflictGraph B K rstar ε G
  let S0 := st.conflictGoodVertices B K rstar ε G L
  rcases Finset.mem_image.mp hz with ⟨r0, hr0, hz_eq⟩
  have hr0ne : r0 ≠ rstar := (Finset.mem_filter.mp hr0).2
  have hne : st.refImage K rstar φ ≠ z := by
    intro h
    have hφeq : φ (Sum.inl rstar) = φ (Sum.inl r0) := by
      rw [hz_eq]
      exact h
    have hinl : (Sum.inl rstar : st.BlowupVertex K) = Sum.inl r0 := hIsCopy.1 hφeq
    exact hr0ne (Sum.inl.inj hinl).symm
  have hx0_mem := hVert (Sum.inl rstar)
  have hz_mem : φ (Sum.inl r0) ∈ S.filter (fun x => x ∈ S0) := hVert (Sum.inl r0)
  have hx0S : st.refImage K rstar φ ∈ S := by
    simpa [LeafRootedTree.refImage] using (Finset.mem_filter.mp hx0_mem).1
  have hx0S0 : st.refImage K rstar φ ∈ S0 := by
    simpa [LeafRootedTree.refImage] using (Finset.mem_filter.mp hx0_mem).2
  have hzS : z ∈ S := by
    rw [← hz_eq]
    exact (Finset.mem_filter.mp hz_mem).1
  have hzS0 : z ∈ S0 := by
    rw [← hz_eq]
    exact (Finset.mem_filter.mp hz_mem).2
  intro hzBad
  have hAdj : H.Adj (st.refImage K rstar φ) z := ⟨hne, Or.inl hzBad⟩
  exact hSind (st.refImage K rstar φ) hx0S z hzS hx0S0 hzS0 hAdj

lemma new_group_contradiction (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hgood : st.IsMaximalGood B K rstar y ε G)
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (hEret_vert : ∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S)
    (hSind : ∀ x ∈ S, ∀ z ∈ S,
      x ∈ st.conflictGoodVertices B K rstar ε G L →
      z ∈ st.conflictGoodVertices B K rstar ε G L →
      ¬ (st.conflictGraph B K rstar ε G).Adj x z)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    (φ' : st.BlowupVertex K → ↥T)
    (hcopy : st.IsClassCopy K
      (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T) φ') :
    False := by
  classical
  let φ : st.BlowupVertex K → W := fun x => (φ' x).1.1
  have hdata := st.copy_in_prunedHost B K rstar y ε G L S Eret hEret_sub hyadj
    T φ' hcopy φ rfl
  have hIsCopy : st.IsClassCopy K B φ := hdata.1
  have hRef : st.groupRefEdges K rstar y φ ⊆ Eret := hdata.2.1
  have hVert : ∀ x, φ x ∈
      st.retainedVertices B K rstar ε G L S := hdata.2.2
  have hφnotG : φ ∉ G :=
    st.group_not_mem_of_refEdges_Eret B K rstar y ε G L Eret φ hK hRef hEret_sub
  have hvalidG : st.RegistrationValid B K rstar y G := hgood.1.1
  have hloadG : st.LoadBound B K rstar ε G := hgood.1.2
  have hvalidInsert : st.RegistrationValid B K rstar y (insert φ G) := by
    constructor
    · intro ψ hψ
      rw [Finset.mem_insert] at hψ
      rcases hψ with rfl | hψG
      · exact hIsCopy
      · exact hvalidG.1 ψ hψG
    · intro ψ hψ χ hχ hne
      rw [Finset.mem_insert] at hψ hχ
      rcases hψ with rfl | hψG <;> rcases hχ with rfl | hχG
      · exact (hne rfl).elim
      · exact st.groupRefEdges_disjoint_of_mem B K rstar y ε G L Eret φ hRef hEret_sub hχG
      · exact (st.groupRefEdges_disjoint_of_mem B K rstar y ε G L Eret φ hRef hEret_sub hψG).symm
      · exact hvalidG.2 ψ hψG χ hχG hne
  have hloadInsert : st.LoadBound B K rstar ε (insert φ G) := by
    intro x z
    have hlin := st.load_insert K rstar G φ hφnotG x z
    by_cases hcond : st.refImage K rstar φ = x ∧ z ∈ st.nonRefRoots K rstar φ
    · have havoid : z ∉ st.badRootSet B K rstar ε G (st.refImage K rstar φ) :=
        st.nonRefRoots_avoid_bad B K rstar y ε G L S φ hIsCopy hVert hSind hcond.2
      have hnotGt : ¬ ((st.load K rstar G x z : ℝ) > ε * B.avgDegree - K) := by
        intro hgt
        apply havoid
        have hgt' : (st.load K rstar G (st.refImage K rstar φ) z : ℝ) >
            ε * B.avgDegree - K := by
          simpa [hcond.1] using hgt
        rw [badRootSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hgt'⟩
      have hloadle : (st.load K rstar G x z : ℝ) ≤ ε * B.avgDegree - K :=
        le_of_not_gt hnotGt
      have hlin' : st.load K rstar (insert φ G) x z = st.load K rstar G x z + K := by
        rw [hlin, if_pos hcond]
      have hcast : (st.load K rstar (insert φ G) x z : ℝ) =
          (st.load K rstar G x z : ℝ) + K := by
        rw [hlin']
        push_cast
        ring
      rw [hcast]
      linarith
    · have hlin' : st.load K rstar (insert φ G) x z = st.load K rstar G x z := by
        rw [hlin, if_neg hcond, add_zero]
      rw [hlin']
      exact hloadG x z
  have hins : st.GoodRegistration B K rstar y ε (insert φ G) :=
    ⟨hvalidInsert, hloadInsert⟩
  exact hφnotG (st.mem_of_insert_good hgood hins)

lemma retainedHost_edgeFinset_card_ge (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (hEret_vert : ∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S) :
    Eret.card ≤
      (st.retainedHost B K rstar y ε G L S Eret hEret_sub).G.edgeFinset.card := by
  classical
  let Sgood := st.retainedVertices B K rstar ε G L S
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let f : ↥Eret → ↥(Br.G.edgeSet) := fun p =>
    let hverts := st.mem_retainedVertex_of_mem_Eret B K rstar y ε G L S Eret
      hEret_sub p.2 (hEret_vert p.1 p.2)
    let x : ↥Sgood := ⟨p.1.1, hverts.1⟩
    let y : ↥Sgood := ⟨p.1.2, hverts.2⟩
    have hAdj : Br.G.Adj x y := by
      change (x.1, y.1) ∈ Eret ∨ (y.1, x.1) ∈ Eret
      exact Or.inl p.2
    ⟨s(x, y), (SimpleGraph.mem_edgeSet (G := Br.G)).mpr hAdj⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hval : (f p).1 = (f q).1 := congrArg Subtype.val hpq
    have hmap := congrArg (Sym2.map (Subtype.val : ↥Sgood → W)) hval
    have hEret_or : Eret ⊆ orientedHostEdges B (st.colour rstar.1) :=
      hEret_sub.trans (st.goodUnregisteredEdges_subset_oriented B K rstar y ε G L)
    have hpO : p.1 ∈ orientedHostEdges B (st.colour rstar.1) := hEret_or p.2
    have hqO : q.1 ∈ orientedHostEdges B (st.colour rstar.1) := hEret_or q.2
    have hpqW : p.1 = q.1 :=
      sym2Pair_injOn_oriented B (st.colour rstar.1)
        (Finset.mem_coe.mpr hpO) (Finset.mem_coe.mpr hqO) hmap
    exact Subtype.ext hpqW
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, ← SimpleGraph.edgeFinset_card] at hcard
  exact hcard

lemma prunedHost_degree_le_host (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    ∀ x : ↥T,
      (deg (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G x : ℝ)
        ≤ κ * B.avgDegree := by
  classical
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let Bpr := prunedHost Br T
  intro x
  have hle : deg Bpr.G x ≤ deg B.G x.1.1 := by
    let f : ↥T → W := fun w => w.1.1
    have hmaps : Set.MapsTo f ↑(nbrs Bpr.G x) ↑(nbrs B.G x.1.1) := by
      intro w hw
      rw [Finset.mem_coe, mem_nbrs] at hw
      rw [Finset.mem_coe, mem_nbrs]
      have hBrAdj : Br.G.Adj x.1 w.1 := hw
      exact st.retainedGraph_adj_imp_hostAdj B K rstar y ε G L S Eret hEret_sub hBrAdj
    have hinj : Set.InjOn f ↑(nbrs Bpr.G x) := by
      intro u _ v _ huv
      exact Subtype.ext (Subtype.ext huv)
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simpa [deg] using hcard
  have hBdeg : (deg B.G x.1.1 : ℝ) ≤ κ * B.avgDegree :=
    (B.nearRegular_degreeBounds hNr hn x.1.1).2
  exact (Nat.cast_le.mpr hle).trans hBdeg

lemma prunedHost_min_degree (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    (r : ℕ)
    (hTdeg : ∀ x : ↥T,
      r ≤ (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.degree x) :
    ∀ x : ↥T,
      r ≤ deg (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G x := by
  classical
  intro x
  have hx := hTdeg x
  rw [deg, nbrs_card_eq_degree]
  exact hx

lemma prunedHost_isNearRegular (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    (r : ℕ) {κ c : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hTdeg : ∀ x : ↥T,
      r ≤ (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.degree x)
    (hc : 0 < c) (hdpos : 0 < B.avgDegree)
    (hr : c * B.avgDegree / 2 ≤ (r : ℝ)) :
    (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).IsNearRegular
      (2 * κ / c) := by
  classical
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let Bpr := prunedHost Br T
  have hκpos : 0 < κ := hNr.1
  have hmin : ∀ x : ↥T, (r : ℝ) ≤ (deg Bpr.G x : ℝ) := by
    intro x
    exact Nat.cast_le.mpr
      (st.prunedHost_min_degree B K rstar y ε G L S Eret hEret_sub T r hTdeg x)
  have hmax : ∀ x : ↥T, (deg Bpr.G x : ℝ) ≤ (2 * κ / c) * (r : ℝ) := by
    intro x
    have hBdeg :=
      st.prunedHost_degree_le_host B K rstar y ε G L S Eret hEret_sub T hNr hn x
    have hκd : κ * B.avgDegree ≤ (2 * κ / c) * (r : ℝ) := by
      calc
        κ * B.avgDegree = (2 * κ / c) * (c * B.avgDegree / 2) := by
          field_simp [ne_of_gt hc]
        _ ≤ (2 * κ / c) * (r : ℝ) := by
          apply mul_le_mul_of_nonneg_left hr
          positivity
    exact hBdeg.trans hκd
  refine ⟨?_, (r : ℝ), ?_, hmin, hmax⟩
  · positivity
  · have hpos : 0 < c * B.avgDegree / 2 := by positivity
    linarith

lemma exists_pruned_host_with_edge_bound (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (hEret_vert : ∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S) (r : ℕ) :
    ∃ T : Finset ↥(st.retainedVertices B K rstar ε G L S),
      (∀ x : ↥T,
        r ≤ (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.degree x) ∧
      Eret.card ≤
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card +
          (st.retainedVertices B K rstar ε G L S).card * r := by
  classical
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  obtain ⟨T, hTdeg, hTloss⟩ := exists_min_degree_induce Br.G r
  refine ⟨T, ?_, ?_⟩
  · intro x
    exact hTdeg x
  · have h1 :=
      st.retainedHost_edgeFinset_card_ge B K rstar y ε G L S Eret hEret_sub hEret_vert
    have h2 : Br.G.edgeFinset.card ≤
        (prunedHost Br T).G.edgeFinset.card +
          (st.retainedVertices B K rstar ε G L S).card * r := by
      have h := hTloss
      rw [Fintype.card_coe] at h
      have hcard : (prunedHost Br T).G.edgeFinset.card =
          (Br.G.induce (T : Set ↥(st.retainedVertices B K rstar ε G L S))).edgeFinset.card := by
        congr 1
      rw [hcard]
      exact h
    exact h1.trans h2

lemma highConflictVertices_card_mul_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ) :
    (st.highConflictVertices B K rstar ε G L).card * L ≤
      2 * (st.conflictGraph B K rstar ε G).edgeFinset.card := by
  classical
  unfold highConflictVertices
  exact card_high_degree_mul_le (st.conflictGraph B K rstar ε G) L

lemma conflictGraph_edgeFinset_card_le_real (B : BipartiteHost W) (K : ℕ)
    (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) {κ : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hε : 0 < ε) (hd : 2 * (K : ℝ) ≤ ε * B.avgDegree) :
    ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) ≤
      (B.n : ℝ) * (2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε) := by
  classical
  let H := st.conflictGraph B K rstar ε G
  let C : ℝ := 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε
  have hnat : H.edgeFinset.card ≤ ∑ x : W, (st.badRootSet B K rstar ε G x).card :=
    st.conflictGraph_edgeFinset_card_le B K rstar ε G
  have hsum : (∑ x : W, ((st.badRootSet B K rstar ε G x).card : ℝ)) ≤ ∑ x : W, C := by
    apply Finset.sum_le_sum
    intro x _
    exact st.badRootSet_card_le B K rstar y G x hK hyadj hvalid hNr hn hε hd
  have hconst : (∑ x : W, C) = (B.n : ℝ) * C := by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
  calc
    ((H.edgeFinset.card : ℕ) : ℝ)
        ≤ ((∑ x : W, (st.badRootSet B K rstar ε G x).card : ℕ) : ℝ) := by
          exact_mod_cast hnat
    _ = ∑ x : W, ((st.badRootSet B K rstar ε G x).card : ℝ) := by
          rw [Nat.cast_sum]
    _ ≤ ∑ x : W, C := hsum
    _ = (B.n : ℝ) * C := hconst

lemma exists_independent_retained_edges_with_lower_bound
    (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ) {κ γ C : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hvalid : st.RegistrationValid B K rstar y G)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hε : 0 < ε) (hd : 2 * (K : ℝ) ≤ ε * B.avgDegree)
    (hγ : 0 < γ) (hLpos : 0 < L)
    (hCdef : C = 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε)
    (hC : C ≤ γ * B.avgDegree / 4)
    (hL : 8 * C * κ / γ ≤ (L : ℝ))
    (hunreg : γ * (B.n : ℝ) * B.avgDegree ≤
      (st.unregisteredEdges B K rstar y G).card) :
    ∃ (S : Finset W) (Eret : Finset (W × W)),
      (∀ x ∈ S, ∀ z ∈ S,
        x ∈ st.conflictGoodVertices B K rstar ε G L →
        z ∈ st.conflictGoodVertices B K rstar ε G L →
        ¬ (st.conflictGraph B K rstar ε G).Adj x z) ∧
      Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L ∧
      (∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S) ∧
      (st.goodUnregisteredEdges B K rstar y ε G L).card ≤
        Eret.card * 2 ^ (2 * L + 2) ∧
      (γ / (2 * (2 : ℝ) ^ (2 * L + 2))) * (B.n : ℝ) * B.avgDegree ≤
        (Eret.card : ℝ) := by
  classical
  let n : ℝ := B.n
  let d : ℝ := B.avgDegree
  let P : ℝ := (2 : ℝ) ^ (2 * L + 2)
  have hκpos : 0 < κ := hNr.1
  have hdpos : 0 < d := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    change 0 < B.avgDegree
    nlinarith [hε, hd, hKpos]
  have hnpos : 0 < n := by
    change 0 < (B.n : ℝ)
    exact_mod_cast hn
  have hLposR : 0 < (L : ℝ) := by exact_mod_cast hLpos
  have hPpos : 0 < P := by
    unfold P
    positivity
  have hHedge := st.conflictGraph_edgeFinset_card_le_real B K rstar y ε G
    hK hyadj hvalid hNr hn hε hd
  have hHedge' : ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) ≤ n * C := by
    have h := hHedge
    rw [← hCdef] at h
    simpa [n] using h
  have hL' : 8 * C * κ ≤ (L : ℝ) * γ := by
    have h := (div_le_iff₀ hγ).mp hL
    nlinarith [h]
  have hkey : 2 * C * κ ≤ (γ / 4) * (L : ℝ) := by nlinarith [hL']
  have hC' : C ≤ γ * d / 4 := by simpa [d] using hC
  have hH_le : ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) ≤
      (γ / 4) * (n * d) := by
    have h1 : n * C ≤ n * (γ * d / 4) :=
      mul_le_mul_of_nonneg_left hC' (le_of_lt hnpos)
    have h2 : n * (γ * d / 4) = (γ / 4) * (n * d) := by ring
    exact hHedge'.trans (h1.trans_eq h2)
  have hhighR : ((st.highConflictVertices B K rstar ε G L).card : ℝ) * (L : ℝ) ≤
      2 * ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) := by
    exact_mod_cast st.highConflictVertices_card_mul_le B K rstar ε G L
  have hhigh_le : ((st.highConflictVertices B K rstar ε G L).card : ℝ) * (κ * d) ≤
      (γ / 4) * (n * d) := by
    have hstep2 :
        ((st.highConflictVertices B K rstar ε G L).card : ℝ) * (L : ℝ) * (κ * d) ≤
          2 * ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) * (κ * d) := by
      apply mul_le_mul_of_nonneg_right hhighR
      positivity
    have hstep3 :
        2 * ((st.conflictGraph B K rstar ε G).edgeFinset.card : ℝ) * (κ * d) ≤
          2 * (n * C) * (κ * d) := by
      apply mul_le_mul_of_nonneg_right
      · nlinarith [hHedge']
      · positivity
    have hstep4 : 2 * (n * C) * (κ * d) ≤ (γ / 4) * (n * d) * (L : ℝ) := by
      calc
        2 * (n * C) * (κ * d) = (n * d) * (2 * C * κ) := by ring
        _ ≤ (n * d) * ((γ / 4) * (L : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hkey
          positivity
        _ = (γ / 4) * (n * d) * (L : ℝ) := by ring
    have hstep5 :
        ((st.highConflictVertices B K rstar ε G L).card : ℝ) * (L : ℝ) * (κ * d) ≤
          (γ / 4) * (n * d) * (L : ℝ) := hstep2.trans (hstep3.trans hstep4)
    nlinarith [hstep5, hLposR]
  have hloss := st.unregistered_card_le_good_add_losses_real B K rstar y ε G L hNr hn
  have hunreg' : γ * (n * d) ≤
      (st.unregisteredEdges B K rstar y G).card := by
    simpa [n, d, mul_assoc] using hunreg
  have hgood_ge : (γ / 2) * (n * d) ≤
      (st.goodUnregisteredEdges B K rstar y ε G L).card := by
    nlinarith [hloss, hH_le, hhigh_le, hunreg']
  obtain ⟨S, Eret, hSind, hEret_sub, hEret_vert, hEret_bound⟩ :=
    st.exists_independent_retained_edges B K rstar y ε G L
  have hEret_boundR :
      ((st.goodUnregisteredEdges B K rstar y ε G L).card : ℝ) ≤
        (Eret.card : ℝ) * P := by
    have h : ((st.goodUnregisteredEdges B K rstar y ε G L).card : ℝ) ≤
        ((Eret.card * 2 ^ (2 * L + 2) : ℕ) : ℝ) := by exact_mod_cast hEret_bound
    simpa [P] using h
  have hstep : (γ / 2) * (n * d) ≤ (Eret.card : ℝ) * P :=
    hgood_ge.trans hEret_boundR
  have hdiv : ((γ / 2) * (n * d)) / P ≤ (Eret.card : ℝ) :=
    (div_le_iff₀ hPpos).mpr hstep
  have hEq : ((γ / 2) * (n * d)) / P = (γ / (2 * P)) * (n * d) := by
    field_simp [hPpos.ne']
  have hEret_ge : (γ / (2 * P)) * (n * d) ≤ (Eret.card : ℝ) := by
    rwa [hEq] at hdiv
  refine ⟨S, Eret, hSind, hEret_sub, hEret_vert, hEret_bound, ?_⟩
  simpa [P, n, d, mul_assoc] using hEret_ge

lemma exists_pruned_host_with_lower_bound (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (hEret_vert : ∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S)
    (r : ℕ) (c : ℝ) (hc : 0 < c)
    (hEret_ge : c * (B.n : ℝ) * B.avgDegree ≤ (Eret.card : ℝ))
    (hr : (r : ℝ) ≤ c * B.avgDegree / 2) :
    ∃ T : Finset ↥(st.retainedVertices B K rstar ε G L S),
      (∀ x : ↥T,
        r ≤ (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.degree x) ∧
      (c / 2) * (B.n : ℝ) * B.avgDegree ≤
        ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨T, hTdeg, hTloss⟩ :=
    st.exists_pruned_host_with_edge_bound B K rstar y ε G L S Eret hEret_sub hEret_vert r
  refine ⟨T, hTdeg, ?_⟩
  have hcard_le : ((st.retainedVertices B K rstar ε G L S).card : ℝ) ≤ (B.n : ℝ) := by
    have h := Finset.card_le_univ (st.retainedVertices B K rstar ε G L S)
    have hR : ((st.retainedVertices B K rstar ε G L S).card : ℝ) ≤
        (Fintype.card W : ℝ) := by exact_mod_cast h
    simpa [B.n_eq_card] using hR
  have hlossR : (Eret.card : ℝ) ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card : ℝ) +
        ((st.retainedVertices B K rstar ε G L S).card : ℝ) * (r : ℝ) := by
    have h : (Eret.card : ℕ) ≤
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card +
          (st.retainedVertices B K rstar ε G L S).card * r := hTloss
    have hR : (Eret.card : ℝ) ≤
        (((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card +
          (st.retainedVertices B K rstar ε G L S).card * r : ℕ) : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_add, Nat.cast_mul] using hR
  have hmul : ((st.retainedVertices B K rstar ε G L S).card : ℝ) * (r : ℝ) ≤
      (c / 2) * (B.n : ℝ) * B.avgDegree := by
    calc
      ((st.retainedVertices B K rstar ε G L S).card : ℝ) * (r : ℝ)
          ≤ (B.n : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (B.n : ℝ) * (c * B.avgDegree / 2) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (c / 2) * (B.n : ℝ) * B.avgDegree := by ring
  have hloss' : (Eret.card : ℝ) ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card : ℝ) +
        (c / 2) * (B.n : ℝ) * B.avgDegree :=
    hlossR.trans (by linarith [hmul])
  nlinarith [hEret_ge, hloss']

lemma prunedHost_card_lower_bound (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    {κ c : ℝ} (hK : 0 < K) (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hε : 0 < ε) (hd : 2 * (K : ℝ) ≤ ε * B.avgDegree)
    (he' : c * (B.n : ℝ) * B.avgDegree ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G.edgeFinset.card : ℝ)) :
    2 * c * (B.n : ℝ) / κ ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ) := by
  classical
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let Bpr := prunedHost Br T
  have hκpos : 0 < κ := hNr.1
  have hdeg_le : ∀ v : ↥T, (Bpr.G.degree v : ℝ) ≤ κ * B.avgDegree := by
    intro v
    have h := st.prunedHost_degree_le_host B K rstar y ε G L S Eret hEret_sub T hNr hn v
    simpa [deg, nbrs_card_eq_degree] using h
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := Bpr.G)
  have hsumR : (∑ v : ↥T, (Bpr.G.degree v : ℝ)) =
      2 * (Bpr.G.edgeFinset.card : ℝ) := by
    have h : ((∑ v : ↥T, Bpr.G.degree v : ℕ) : ℝ) =
        (2 * Bpr.G.edgeFinset.card : ℕ) := by
      exact_mod_cast hsum
    simpa [Nat.cast_sum] using h
  have hsum_le : (∑ v : ↥T, (Bpr.G.degree v : ℝ)) ≤
      (Bpr.n : ℝ) * (κ * B.avgDegree) := by
    calc
      (∑ v : ↥T, (Bpr.G.degree v : ℝ)) ≤ ∑ v : ↥T, (κ * B.avgDegree) := by
        apply Finset.sum_le_sum
        intro v _
        exact hdeg_le v
      _ = (Bpr.n : ℝ) * (κ * B.avgDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [BipartiteHost.n]
  have h2e : 2 * (Bpr.G.edgeFinset.card : ℝ) ≤
      (Bpr.n : ℝ) * (κ * B.avgDegree) := by
    rw [← hsumR]
    exact hsum_le
  have hA : 2 * (c * (B.n : ℝ) * B.avgDegree) ≤ 2 * (Bpr.G.edgeFinset.card : ℝ) := by
    nlinarith [he']
  have hB : 2 * (c * (B.n : ℝ) * B.avgDegree) ≤
      (Bpr.n : ℝ) * (κ * B.avgDegree) := hA.trans h2e
  have hdpos : 0 < B.avgDegree := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    nlinarith [hε, hd, hKpos]
  have hB' : (2 * c * (B.n : ℝ)) * B.avgDegree ≤
      ((Bpr.n : ℝ) * κ) * B.avgDegree := by
    calc
      (2 * c * (B.n : ℝ)) * B.avgDegree =
          2 * (c * (B.n : ℝ) * B.avgDegree) := by ring
      _ ≤ (Bpr.n : ℝ) * (κ * B.avgDegree) := hB
      _ = ((Bpr.n : ℝ) * κ) * B.avgDegree := by ring
  have hC : 2 * c * (B.n : ℝ) ≤ (Bpr.n : ℝ) * κ :=
    (mul_le_mul_iff_of_pos_right hdpos).mp hB'
  exact (div_le_iff₀ hκpos).mpr hC

lemma mul_div_rpow_eq (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    b * (a / b) ^ r = a ^ r * b ^ (1 - r) := by
  have hbpow_pos : 0 < b ^ r := Real.rpow_pos_of_pos hb r
  rw [Real.div_rpow ha (le_of_lt hb)]
  have hb1 : b ^ (1 - r) = b / b ^ r := by
    rw [Real.rpow_sub hb 1 r, Real.rpow_one]
  rw [hb1]
  field_simp [hbpow_pos.ne']

lemma rpow_density_inequality (n n' d d' c lam p p' : ℝ)
    (hn : 0 < n) (hn' : 0 < n') (hd : 0 < d) (hd' : 0 < d')
    (hnle : n' ≤ n) (hdge : c * d / 2 ≤ d') (hc : 0 < c) (hlam : 1 < lam)
    (hp : p = d / n) (hp' : p' = d' / n') :
    (c / 2) ^ lam * (n * p ^ lam) ≤ n' * p' ^ lam := by
  have hdlam : 0 < lam := by linarith
  have hd'ge' : c / 2 * d ≤ d' := by nlinarith [hdge]
  have hd'_pow : (c / 2) ^ lam * d ^ lam ≤ d' ^ lam := by
    have hbase : 0 ≤ c / 2 * d := by positivity
    have h := Real.rpow_le_rpow hbase hd'ge' (le_of_lt hdlam)
    rwa [Real.mul_rpow (by positivity) (le_of_lt hd)] at h
  have hpow_n : n ^ (1 - lam) ≤ n' ^ (1 - lam) := by
    have hbase : 0 ≤ n' := le_of_lt hn'
    have hpow : n' ^ (lam - 1) ≤ n ^ (lam - 1) :=
      Real.rpow_le_rpow hbase hnle (by linarith)
    have hneg : (1 : ℝ) - lam = -(lam - 1) := by ring
    rw [hneg, Real.rpow_neg (le_of_lt hn), Real.rpow_neg (le_of_lt hn')]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn' (lam - 1)) hpow
  have hleft : n * p ^ lam = d ^ lam * n ^ (1 - lam) := by
    rw [hp]
    exact mul_div_rpow_eq d n lam (le_of_lt hd) hn
  have hright : n' * p' ^ lam = d' ^ lam * n' ^ (1 - lam) := by
    rw [hp']
    exact mul_div_rpow_eq d' n' lam (le_of_lt hd') hn'
  calc
    (c / 2) ^ lam * (n * p ^ lam) = (c / 2) ^ lam * d ^ lam * n ^ (1 - lam) := by
      rw [hleft]; ring
    _ ≤ d' ^ lam * n ^ (1 - lam) := by
      apply mul_le_mul_of_nonneg_right hd'_pow
      exact Real.rpow_nonneg (le_of_lt hn) _
    _ ≤ d' ^ lam * n' ^ (1 - lam) := by
      apply mul_le_mul_of_nonneg_left hpow_n
      exact Real.rpow_nonneg (le_of_lt hd') _
    _ = n' * p' ^ lam := by rw [← hright]

lemma prunedHost_n_le (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S)) :
    (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n ≤ B.n := by
  classical
  have hcard : Fintype.card ↥T ≤ Fintype.card W :=
    Fintype.card_le_of_injective (fun x : ↥T => x.1.1) (by
      intro x y hxy
      exact Subtype.ext (Subtype.ext hxy))
  simpa [BipartiteHost.n] using hcard

lemma prunedHost_power_lower_bound (B : BipartiteHost W) (K : ℕ) (rstar : st.Root)
    (y : st.Inner) (ε : ℝ) (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    (r : ℕ) {c lam : ℝ} (hc : 0 < c) (hlam : 1 < lam)
    (hdpos : 0 < B.avgDegree)
    (hmin : ∀ x : ↥T,
      (r : ℝ) ≤
        (deg (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).G x : ℝ))
    (hr : c * B.avgDegree / 2 ≤ (r : ℝ))
    (hn'pos : 0 < (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n)
    (hn'_le : (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n ≤ B.n) :
    (c / 2) ^ lam * ((B.n : ℝ) * B.p ^ lam) ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ) *
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).p ^ lam := by
  classical
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let Bpr := prunedHost Br T
  let n : ℝ := B.n
  let n' : ℝ := Bpr.n
  let d : ℝ := B.avgDegree
  let d' : ℝ := Bpr.avgDegree
  have hnpos_nat : 0 < B.n := lt_of_lt_of_le hn'pos hn'_le
  have hnpos : 0 < n := by
    change 0 < (B.n : ℝ)
    exact_mod_cast hnpos_nat
  have hn'posR : 0 < n' := by
    change 0 < (Bpr.n : ℝ)
    exact_mod_cast hn'pos
  have hn'_leR : n' ≤ n := by
    change (Bpr.n : ℝ) ≤ (B.n : ℝ)
    exact_mod_cast hn'_le
  have hdeg_ge : ∀ x : ↥T, c * d / 2 ≤ (deg Bpr.G x : ℝ) := by
    intro x
    have hx := hmin x
    have hr' : c * d / 2 ≤ (r : ℝ) := by simpa [d] using hr
    linarith
  have hsum_ge : n' * (c * d / 2) ≤ ∑ x : ↥T, (deg Bpr.G x : ℝ) := by
    calc
      n' * (c * d / 2) = ∑ x : ↥T, (c * d / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [BipartiteHost.n, n']
      _ ≤ ∑ x : ↥T, (deg Bpr.G x : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        exact hdeg_ge x
  have hd'_ge : c * d / 2 ≤ d' := by
    change c * d / 2 ≤ Bpr.avgDegree
    rw [Bpr.avgDegree_eq_sum_deg_div]
    rw [le_div_iff₀ hn'posR]
    nlinarith [hsum_ge]
  have hd'pos : 0 < d' := by
    have hcd : 0 < c * d / 2 := by positivity
    linarith
  have hmain := rpow_density_inequality n n' d d' c lam B.p Bpr.p
    hnpos hn'posR (by simpa [d] using hdpos) hd'pos hn'_leR hd'_ge hc hlam rfl rfl
  simpa [n, n', Bpr] using hmain

lemma n_pos_of_edgeFinset_pos {V : Type*} [Fintype V] [DecidableEq V]
    (B : BipartiteHost V) (h : 0 < B.G.edgeFinset.card) : 0 < B.n := by
  classical
  rw [Finset.card_pos] at h
  rcases h with ⟨e, he⟩
  rw [SimpleGraph.mem_edgeFinset] at he
  revert he
  induction e using Sym2.ind with
  | _ a b =>
      intro he
      rw [SimpleGraph.mem_edgeSet] at he
      exact Fintype.card_pos_iff.mpr ⟨a⟩

lemma registration_construction
    (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    {κ γ C c_e c_nr lam : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hgood : st.IsMaximalGood B K rstar y ε G)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hε : 0 < ε) (hd : 2 * (K : ℝ) ≤ ε * B.avgDegree)
    (hγ : 0 < γ) (hLpos : 0 < L)
    (hCdef : C = 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε)
    (hC : C ≤ γ * B.avgDegree / 4)
    (hL : 8 * C * κ / γ ≤ (L : ℝ))
    (hunreg : γ * (B.n : ℝ) * B.avgDegree ≤
      (st.unregisteredEdges B K rstar y G).card)
    (hc_e_def : c_e = γ / (2 * (2 : ℝ) ^ (2 * L + 2)))
    (hc_e : 0 < c_e) (hc_nr : 0 < c_nr)
    (r : ℕ)
    (hr_nr : c_nr * B.avgDegree / 2 ≤ (r : ℝ))
    (hr_edge : (r : ℝ) ≤ c_e * B.avgDegree / 2)
    (hlam : 1 < lam) :
    ∃ (S : Finset W) (Eret : Finset (W × W))
      (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L),
      (∀ x ∈ S, ∀ z ∈ S,
        x ∈ st.conflictGoodVertices B K rstar ε G L →
        z ∈ st.conflictGoodVertices B K rstar ε G L →
        ¬ (st.conflictGraph B K rstar ε G).Adj x z) ∧
      (∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S) ∧
      ∃ T : Finset ↥(st.retainedVertices B K rstar ε G L S),
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).IsNearRegular
          (2 * κ / c_nr) ∧
        (c_e * (B.n : ℝ) / κ ≤
          ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ)) ∧
        ((c_nr / 2) ^ lam * ((B.n : ℝ) * B.p ^ lam) ≤
          ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ) *
            (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).p ^ lam) := by
  classical
  obtain ⟨S, Eret, hSind, hEret_sub, hEret_vert, _hgood_le, hEret_ge⟩ :=
    st.exists_independent_retained_edges_with_lower_bound B K rstar y ε G L
      hK hyadj hgood.1.1 hNr hn hε hd hγ hLpos hCdef hC hL hunreg
  have hEret_ge' : c_e * (B.n : ℝ) * B.avgDegree ≤ (Eret.card : ℝ) := by
    rw [← hc_e_def] at hEret_ge
    exact hEret_ge
  obtain ⟨T, hTdeg, hBpr_edge⟩ :=
    st.exists_pruned_host_with_lower_bound B K rstar y ε G L S Eret hEret_sub hEret_vert
      r c_e hc_e hEret_ge' hr_edge
  let Br := st.retainedHost B K rstar y ε G L S Eret hEret_sub
  let Bpr := prunedHost Br T
  have hmin : ∀ x : ↥T, (r : ℝ) ≤ (deg Bpr.G x : ℝ) := by
    intro x
    exact_mod_cast
      (st.prunedHost_min_degree B K rstar y ε G L S Eret hEret_sub T r hTdeg x)
  have hdpos : 0 < B.avgDegree := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    nlinarith [hε, hd, hKpos]
  have hBpr_nr0 : Bpr.IsNearRegular (2 * κ / c_nr) :=
    st.prunedHost_isNearRegular B K rstar y ε G L S Eret hEret_sub T r hNr hn
      hTdeg hc_nr hdpos hr_nr
  have hcard_lb : c_e * (B.n : ℝ) / κ ≤ (Bpr.n : ℝ) := by
    have h := st.prunedHost_card_lower_bound (c := c_e / 2) B K rstar y ε G L S Eret
      hEret_sub T hK hNr hn hε hd hBpr_edge
    have heq : 2 * (c_e / 2) * (B.n : ℝ) / κ = c_e * (B.n : ℝ) / κ := by ring
    rwa [heq] at h
  have hedge_pos : 0 < Bpr.G.edgeFinset.card := by
    have hpos : 0 < (c_e / 2) * (B.n : ℝ) * B.avgDegree := by positivity
    have hgt : (0 : ℝ) < (Bpr.G.edgeFinset.card : ℝ) := lt_of_lt_of_le hpos hBpr_edge
    exact_mod_cast hgt
  have hn'pos : 0 < Bpr.n := n_pos_of_edgeFinset_pos Bpr hedge_pos
  have hn'_le : Bpr.n ≤ B.n :=
    st.prunedHost_n_le B K rstar y ε G L S Eret hEret_sub T
  have hpow_lb : (c_nr / 2) ^ lam * ((B.n : ℝ) * B.p ^ lam) ≤
      (Bpr.n : ℝ) * Bpr.p ^ lam :=
    st.prunedHost_power_lower_bound B K rstar y ε G L S Eret hEret_sub T
      r hc_nr hlam hdpos hmin hr_nr hn'pos hn'_le
  exact ⟨S, Eret, hEret_sub, hSind, hEret_vert, T, hBpr_nr0, hcard_lb, hpow_lb⟩

lemma registration_contradiction_from_copy_condition
    (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    {κ c_e c_nr lam : ℝ} {n0' : ℕ} {M0' κ' : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hgood : st.IsMaximalGood B K rstar y ε G)
    (S : Finset W) (Eret : Finset (W × W))
    (hEret_sub : Eret ⊆ st.goodUnregisteredEdges B K rstar y ε G L)
    (hSind : ∀ x ∈ S, ∀ z ∈ S,
      x ∈ st.conflictGoodVertices B K rstar ε G L →
      z ∈ st.conflictGoodVertices B K rstar ε G L →
      ¬ (st.conflictGraph B K rstar ε G).Adj x z)
    (hEret_vert : ∀ p ∈ Eret, p.1 ∈ S ∧ p.2 ∈ S)
    (T : Finset ↥(st.retainedVertices B K rstar ε G L S))
    (hBpr_nr : (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).IsNearRegular
      (2 * κ / c_nr))
    (hcard_lb : c_e * (B.n : ℝ) / κ ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ))
    (hpow_lb : (c_nr / 2) ^ lam * ((B.n : ℝ) * B.p ^ lam) ≤
      ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ) *
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).p ^ lam)
    (hκ' : κ' = 2 * κ / c_nr)
    (hord : (n0' : ℝ) ≤ c_e * (B.n : ℝ) / κ)
    (hdens : M0' ≤ (c_nr / 2) ^ lam * ((B.n : ℝ) * B.p ^ lam))
    (hind : (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).IsNearRegular κ' →
      n0' ≤ (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n →
      M0' ≤ ((prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).n : ℝ) *
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T).p ^ lam →
      HasClassPreservingCopy st K
        (prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T)) :
    False := by
  classical
  let Bpr := prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T
  have hBpr_nr' : Bpr.IsNearRegular κ' := by simpa [Bpr, hκ'] using hBpr_nr
  have hBpr_ord : n0' ≤ Bpr.n := by
    have hR : (n0' : ℝ) ≤ (Bpr.n : ℝ) := le_trans hord hcard_lb
    exact_mod_cast hR
  have hBpr_dens : M0' ≤ (Bpr.n : ℝ) * Bpr.p ^ lam := le_trans hdens hpow_lb
  rcases hind hBpr_nr' hBpr_ord hBpr_dens with ⟨φ', hφ'inj, hφ'hom, hφ'col⟩
  have hcopy : st.IsClassCopy K Bpr φ' := ⟨hφ'inj, hφ'hom, hφ'col⟩
  exact st.new_group_contradiction B K rstar y ε G L S Eret hK hyadj hgood
    hEret_sub hEret_vert hSind T φ' hcopy

end LeafRootedTree

end LeafCondition
