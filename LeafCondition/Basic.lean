import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic

/-!
# Basic definitions for the paper

This file fixes the graph-theoretic conventions and the definitions used in the
formalisation of Theorem 1.3 of *A leaf condition for the Bukh–Conlon conjecture*.
-/

namespace LeafCondition

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Graph counting -/

/-- The neighbour set of `v` as a finset. -/
noncomputable def nbrs (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u => G.Adj v u)

lemma mem_nbrs {G : SimpleGraph V} {v u : V} : u ∈ nbrs G v ↔ G.Adj v u := by
  classical
  simp [nbrs]

/-- The degree of a vertex. -/
noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (nbrs G v).card

/-- The neighbour set as a `Finset` obtained from Mathlib's `neighborSet`. -/
noncomputable def nbrsSet (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact (G.neighborSet v).toFinset

lemma nbrs_eq_nbrsSet (G : SimpleGraph V) (v : V) : nbrs G v = nbrsSet G v := by
  classical
  ext u
  rw [nbrs, nbrsSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Set.mem_toFinset]
  rfl

lemma nbrs_card_eq_degree (G : SimpleGraph V) (v : V) :
    (nbrs G v).card = by classical exact G.degree v := by
  classical
  rw [nbrs_eq_nbrsSet, nbrsSet, SimpleGraph.degree, SimpleGraph.neighborFinset_def]

/-- The number of edges of a graph. -/
noncomputable def ecard (G : SimpleGraph V) : ℕ := by
  classical exact G.edgeFinset.card

/-- Neighbours of `v` inside a vertex set `t`. -/
noncomputable def nbrsIn (G : SimpleGraph V) (v : V) (t : Finset V) : Finset V :=
  nbrs G v ∩ t

lemma mem_nbrsIn {G : SimpleGraph V} {v u : V} {t : Finset V} :
    u ∈ nbrsIn G v t ↔ G.Adj v u ∧ u ∈ t := by
  classical
  simp [nbrsIn, mem_nbrs, and_comm]

/-- Twice the number of edges of `G` with both endpoints in `s`. -/
noncomputable def twoEdgesIn (G : SimpleGraph V) (s : Finset V) : ℕ :=
  ∑ v ∈ s, (nbrsIn G v s).card

/-- The number of edges of `G` with both endpoints in `s`, as a real number. -/
noncomputable def edgesIn (G : SimpleGraph V) (s : Finset V) : ℝ :=
  (twoEdgesIn G s : ℝ) / 2

lemma sum_deg_eq_two_mul_ecard (G : SimpleGraph V) :
    ∑ v, deg G v = 2 * ecard G := by
  classical
  have h1 : ∑ v, deg G v = ∑ v, G.degree v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    exact nbrs_card_eq_degree G v
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges, ecard]

lemma twoEdgesIn_univ (G : SimpleGraph V) : twoEdgesIn G univ = 2 * ecard G := by
  classical
  rw [twoEdgesIn, ← sum_deg_eq_two_mul_ecard]
  simp [deg, nbrsIn]

lemma twoEdgesIn_cast (G : SimpleGraph V) (s : Finset V) :
    (twoEdgesIn G s : ℝ) = 2 * edgesIn G s := by
  rw [edgesIn]
  ring

lemma sum_nbrsIn_comm (G : SimpleGraph V) (s t : Finset V) :
    ∑ v ∈ s, (nbrsIn G v t).card = ∑ v ∈ t, (nbrsIn G v s).card := by
  classical
  have key : ∀ u v : Finset V,
      ∑ x ∈ u, (nbrsIn G x v).card = ∑ x ∈ u, ∑ w ∈ v, (if G.Adj x w then 1 else 0) := by
    intro u v
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfilter : nbrsIn G x v = v.filter (fun w => G.Adj x w) := by
      ext w
      simp [nbrsIn, mem_nbrs, and_comm]
    rw [hfilter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [key s t, key t s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun hh => h hh.symm
    simp [h, h']

lemma card_nbrsIn_union (G : SimpleGraph V) (v : V) {a b : Finset V} (h : Disjoint a b) :
    (nbrsIn G v (a ∪ b)).card = (nbrsIn G v a).card + (nbrsIn G v b).card := by
  classical
  have hunion : nbrsIn G v (a ∪ b) = nbrsIn G v a ∪ nbrsIn G v b := by
    simp [nbrsIn, inter_union_distrib_left]
  have hdisj : Disjoint (nbrsIn G v a) (nbrsIn G v b) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have h1 : u ∈ a := (mem_nbrsIn.mp hu).2
    have h2 : u ∈ b := (mem_nbrsIn.mp hu').2
    exact (Finset.disjoint_left.mp h h1) h2
  rw [hunion, card_union_of_disjoint hdisj]

lemma card_nbrsIn_eq_zero_of_indep (G : SimpleGraph V) {a : Finset V}
    (hind : ∀ u ∈ a, ∀ v ∈ a, ¬ G.Adj u v) {v : V} (hv : v ∈ a) :
    (nbrsIn G v a).card = 0 := by
  classical
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨u, hu⟩
  exact hind v hv u (mem_nbrsIn.mp hu).2 (mem_nbrsIn.mp hu).1

/-! ### Rooted trees -/

lemma subsingleton_of_connected_of_isIsolated {W : Type*} {G : SimpleGraph W}
    (hc : G.Connected) {u : W} (hu : G.IsIsolated u) : Subsingleton W := by
  have key : ∀ a : W, a = u := by
    intro a
    obtain ⟨p⟩ := hc.preconnected u a
    match p with
    | .nil => rfl
    | .cons h _ => exact absurd h (hu _)
  constructor
  intro a b
  rw [key a, key b]

/-- A finite tree together with a non-empty set `R` of roots which is precisely
the set of leaves, such that there is at least one non-root vertex. -/
structure LeafRootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  /-- the underlying simple graph -/
  G : SimpleGraph V
  /-- it is a tree -/
  isTree : G.IsTree
  /-- the root set -/
  R : Finset V
  R_nonempty : R.Nonempty
  /-- the roots are exactly the vertices of degree one -/
  roots_iff_deg_one : ∀ v : V, v ∈ R ↔ deg G v = 1
  /-- there is at least one non-root vertex -/
  I_nonempty : (univ \ R).Nonempty
  /-- a fixed bipartition colouring of the tree -/
  colour : V → Bool
  /-- the colouring is proper -/
  colour_proper : ∀ {u v : V}, G.Adj u v → colour u ≠ colour v

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The set `I = V \ R` of non-root vertices. -/
noncomputable def I : Finset V := univ \ rt.R

/-- `m = |I|`. -/
noncomputable def m : ℕ := rt.I.card

/-- The number of edges `e(T)`. -/
noncomputable def eT : ℕ := ecard rt.G

/-- The density `ρ = e(T)/m`. -/
noncomputable def rho : ℝ := (rt.eT : ℝ) / (rt.m : ℝ)

/-- The number of root neighbours of `v`. -/
noncomputable def dR (v : V) : ℕ := (nbrsIn rt.G v rt.R).card

/-- `e_S = e(T[R ∪ S])`. -/
noncomputable def eS (S : Finset V) : ℝ := edgesIn rt.G (rt.R ∪ S)

/-- The tree is balanced (Definition 2.1 of the paper). -/
noncomputable def Balanced : Prop :=
  ∀ X : Finset V, X ⊆ rt.I → X.Nonempty →
    rt.rho * (X.card : ℝ) ≤ (rt.eT : ℝ) - edgesIn rt.G (univ \ X)

/-- `T` rooted at its leaves is `λ`-admissible. -/
noncomputable def IsAdmissible (lam : ℝ) : Prop :=
  1 < lam ∧ (∀ v ∈ rt.I, 2 ≤ rt.dR v) ∧
    ∀ C : Finset V, C ⊆ rt.I → C.Nonempty →
      (rt.G.induce (C : Set V)).Connected → rt.eS C ≤ lam * (C.card : ℝ)

@[simp] lemma mem_I {v : V} : v ∈ rt.I ↔ v ∉ rt.R := by simp [I]

lemma R_disjoint_I : Disjoint rt.R rt.I := by
  rw [I]
  exact Finset.disjoint_sdiff

lemma univ_eq_union : rt.R ∪ rt.I = univ := by
  rw [I]
  exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

lemma m_pos : 0 < rt.m := by
  rw [m, I]
  exact Finset.card_pos.mpr rt.I_nonempty

lemma R_independent {u v : V} (hu : u ∈ rt.R) (hv : v ∈ rt.R) : ¬ rt.G.Adj u v := by
  classical
  intro huv
  have hdu : rt.G.degree u = 1 := by
    have h := (rt.roots_iff_deg_one u).mp hu
    simpa [deg] using nbrs_card_eq_degree rt.G u ▸ h
  have hdv : rt.G.degree v = 1 := by
    have h := (rt.roots_iff_deg_one v).mp hv
    simpa [deg] using nbrs_card_eq_degree rt.G v ▸ h
  obtain ⟨b, hbadj, hbuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdv
  have hbu : u = b := hbuniq u huv.symm
  have huvne : u ≠ v := huv.ne
  have hconn : (rt.G.induce ({u}ᶜ : Set V)).Connected :=
    rt.isTree.connected.induce_compl_singleton_of_degree_eq_one hdu
  have hiso : (rt.G.induce ({u}ᶜ : Set V)).IsIsolated ⟨v, by
      simpa using huvne.symm⟩ := by
    intro x hx
    have hxadj : rt.G.Adj v x.val := hx
    have hxb : x.val = b := hbuniq x.val hxadj
    have hxu : x.val = u := by rw [hxb, ← hbu]
    exact x.property (by simpa using hxu)
  have hsub := subsingleton_of_connected_of_isIsolated hconn hiso
  obtain ⟨w, hw⟩ := rt.I_nonempty
  have hwR : w ∉ rt.R := by
    rw [← mem_I]
    exact hw
  have hw' : w ∈ ({u}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hwu
    exact hwR (hwu ▸ hu)
  have : (⟨w, hw'⟩ : ↥({u}ᶜ : Set V)) = ⟨v, by simpa using huvne.symm⟩ :=
    Subsingleton.elim _ _
  have hwv : w = v := congrArg Subtype.val this
  exact hwR (hwv ▸ hv)

end LeafRootedTree

/-! ### Rooted blow-ups -/

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The roots, as a type. -/
noncomputable def Root : Type _ := {v : V // v ∈ rt.R}

/-- The non-root vertices, as a type. -/
noncomputable def Inner : Type _ := {v : V // v ∈ rt.I}

noncomputable instance : Fintype rt.Root := by unfold Root; infer_instance
noncomputable instance : DecidableEq rt.Root := by unfold Root; infer_instance
noncomputable instance : Fintype rt.Inner := by unfold Inner; infer_instance
noncomputable instance : DecidableEq rt.Inner := by unfold Inner; infer_instance

/-- The vertex type of the `k`-fold rooted blow-up. -/
noncomputable abbrev BlowupVertex (k : ℕ) := rt.Root ⊕ (Fin k × rt.Inner)

/-- The `k`-fold rooted blow-up `T_R^k`. -/
noncomputable def blowup (k : ℕ) : SimpleGraph (rt.BlowupVertex k) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => False
    | Sum.inl a, Sum.inr q => rt.G.Adj a.1 q.2.1
    | Sum.inr p, Sum.inl b => rt.G.Adj p.2.1 b.1
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ rt.G.Adj p.2.1 q.2.1
  symm := ⟨by
    intro x y h
    rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases x with a | ⟨i, a⟩
    · exact h
    · exact rt.G.loopless.irrefl (a := a.1) h.2⟩

end LeafRootedTree

end LeafCondition
