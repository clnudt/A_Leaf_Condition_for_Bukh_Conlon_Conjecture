import LeafCondition.Basic

/-!
# Balance

Lemma 2.2 of the paper: complement form of balancedness and the decomposition of
`e_S` for a tree rooted at its leaves.
-/

namespace LeafCondition

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Double counting with an independent set -/

lemma edgesIn_union_of_indep (G : SimpleGraph V) {a b : Finset V} (hdisj : Disjoint a b)
    (hind : ∀ u ∈ a, ∀ v ∈ a, ¬ G.Adj u v) :
    edgesIn G (a ∪ b) = edgesIn G b + ∑ v ∈ b, ((nbrsIn G v a).card : ℝ) := by
  classical
  have h2 : twoEdgesIn G (a ∪ b) =
      twoEdgesIn G b + 2 * ∑ v ∈ b, (nbrsIn G v a).card := by
    have hA : ∑ v ∈ a, (nbrsIn G v (a ∪ b)).card =
        ∑ v ∈ a, (nbrsIn G v b).card := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [card_nbrsIn_union G v hdisj, card_nbrsIn_eq_zero_of_indep G hind hv, Nat.zero_add]
    have hB : ∑ v ∈ b, (nbrsIn G v (a ∪ b)).card =
        ∑ v ∈ b, (nbrsIn G v a).card + ∑ v ∈ b, (nbrsIn G v b).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [card_nbrsIn_union G v hdisj]
    have hcomm : ∑ v ∈ a, (nbrsIn G v b).card =
        ∑ v ∈ b, (nbrsIn G v a).card := sum_nbrsIn_comm G a b
    rw [twoEdgesIn, Finset.sum_union hdisj, hA, hB, twoEdgesIn, hcomm]
    ring
  rw [edgesIn, edgesIn, h2]
  push_cast
  ring

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- `e(T)` as a real number. -/
noncomputable def eTR : ℝ := (rt.eT : ℝ)

/-- The deficit `D(S) = ρ|S| - e_S`. -/
noncomputable def deficit (S : Finset V) : ℝ :=
  rt.rho * (S.card : ℝ) - rt.eS S

@[simp] lemma eS_def (S : Finset V) :
    rt.eS S = edgesIn rt.G (rt.R ∪ S) := rfl

@[simp] lemma deficit_def (S : Finset V) :
    rt.deficit S = rt.rho * (S.card : ℝ) - rt.eS S := rfl

lemma I_eq : rt.I = univ \ rt.R := rfl

lemma card_add_card (S : Finset V) (hS : S ⊆ rt.I) :
    (S.card : ℝ) + ((rt.I \ S).card : ℝ) = (rt.m : ℝ) := by
  have h := Finset.card_sdiff_add_card_eq_card hS
  have h2 : S.card + (rt.I \ S).card = rt.m := by
    rw [m]
    omega
  exact_mod_cast h2

lemma univ_sdiff_sdiff (S : Finset V) :
    univ \ (rt.I \ S) = rt.R ∪ S := by
  classical
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_sdiff, mem_I]
  tauto

lemma union_sdiff_eq (S : Finset V) (hS : S ⊆ rt.I) :
    rt.R ∪ (rt.I \ S) = univ \ S := by
  classical
  ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_I]
  constructor
  · rintro (hvR | ⟨hvR, hvS⟩)
    · intro hvS
      exact (Finset.disjoint_left.mp rt.R_disjoint_I hvR) (hS hvS)
    · exact hvS
  · intro hvS
    by_cases hvR : v ∈ rt.R
    · exact Or.inl hvR
    · exact Or.inr ⟨hvR, hvS⟩

lemma rho_mul_m : rt.rho * (rt.m : ℝ) = (rt.eT : ℝ) := by
  have hm : (rt.m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp rt.m_pos
  rw [rho]
  field_simp

lemma eS_I : rt.eS rt.I = (rt.eT : ℝ) := by
  classical
  have h : rt.R ∪ rt.I = univ := rt.univ_eq_union
  rw [eS, h, edgesIn, twoEdgesIn_univ]
  simp [eT, ecard]

/-- `e_S = e(T[S]) + ∑_{v ∈ S} d_R(v)` for `S ⊆ I`. -/
lemma eS_eq (S : Finset V) (hS : S ⊆ rt.I) :
    rt.eS S = edgesIn rt.G S + ∑ v ∈ S, (rt.dR v : ℝ) := by
  classical
  have hdisj : Disjoint rt.R S := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact (Finset.disjoint_left.mp rt.R_disjoint_I hu) (hS hu')
  have hind : ∀ u ∈ rt.R, ∀ v ∈ rt.R, ¬ rt.G.Adj u v :=
    fun u hu v hv => rt.R_independent hu hv
  have h := edgesIn_union_of_indep rt.G hdisj hind
  rw [eS, h]
  rfl

/-- **Lemma 2.2**: balancedness is equivalent to `e_S ≤ ρ|S|` for all `S ⊆ I`. -/
theorem balanced_iff_eS :
    rt.Balanced ↔ ∀ S : Finset V, S ⊆ rt.I → rt.eS S ≤ rt.rho * (S.card : ℝ) := by
  classical
  constructor
  · intro hbal S hS
    by_cases hSI : S = rt.I
    · subst hSI
      change rt.eS rt.I ≤ rt.rho * (rt.m : ℝ)
      rw [rt.eS_I, rt.rho_mul_m]
    · have hproper : rt.I \ S ≠ ∅ := by
        intro h
        have hsub' : rt.I ⊆ S := by
          intro v hv
          by_contra hvS
          have hmem : v ∈ rt.I \ S := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
          rw [h] at hmem
          exact absurd hmem (by simp)
        exact hSI (Finset.Subset.antisymm hS hsub')
      have hne : (rt.I \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hproper
      have h := hbal (rt.I \ S) Finset.sdiff_subset hne
      have h' : rt.rho * ((rt.I \ S).card : ℝ) ≤
          (rt.eT : ℝ) - edgesIn rt.G (rt.R ∪ S) := by
        simpa [rt.univ_sdiff_sdiff S] using h
      have hcard := rt.card_add_card S hS
      have hrho := rt.rho_mul_m
      have hcard' : rt.rho * (S.card : ℝ) +
          rt.rho * ((rt.I \ S).card : ℝ) = (rt.eT : ℝ) := by
        have := congrArg (fun x : ℝ => rt.rho * x) hcard
        simpa [mul_add, hrho] using this
      change edgesIn rt.G (rt.R ∪ S) ≤ rt.rho * (S.card : ℝ)
      nlinarith [h', hcard']
  · intro h X hX hne
    have hX' : edgesIn rt.G (rt.R ∪ (rt.I \ X)) ≤
        rt.rho * ((rt.I \ X).card : ℝ) := by
      simpa [eS] using h (rt.I \ X) Finset.sdiff_subset
    rw [rt.union_sdiff_eq X hX] at hX'
    have hcard := rt.card_add_card X hX
    have hrho := rt.rho_mul_m
    have hcard' : rt.rho * (X.card : ℝ) +
        rt.rho * ((rt.I \ X).card : ℝ) = (rt.eT : ℝ) := by
      have := congrArg (fun x : ℝ => rt.rho * x) hcard
      simpa [mul_add, hrho] using this
    nlinarith [hX', hcard']

end LeafRootedTree

end LeafCondition
