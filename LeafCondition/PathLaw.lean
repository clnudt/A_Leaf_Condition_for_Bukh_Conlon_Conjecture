import LeafCondition.TreeMarginal
import LeafCondition.HostStep
import Mathlib

/-!
# Endpoint laws for random tree homomorphisms on paths

A class-preserving homomorphism from the path `P_n = pathGraph (n + 1)` into a
bipartite host is the same thing as a simple random walk on the host starting
from the degree-weighted class distribution.  This file proves the resulting
endpoint identity and the collision bound.

The proof compares each `treeHomLaw` mass with an explicit product of random-walk
transition probabilities.  For the path, the tree weight has the simple form
`deg(f 0) * ∏_{i=0}^{n-1} deg(f i)⁻¹`, and the endpoint probability is the
`n`-step walk mass.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The alternating two-colouring of the path on `Fin (n + 1)`. -/
def pathColour (n : ℕ) (i : Fin (n + 1)) : Bool :=
  decide (i.val % 2 = 0)

lemma pathColour_zero (n : ℕ) : pathColour n 0 = true := by
  simp [pathColour]

/-- The alternating colouring is proper for the path graph. -/
lemma pathColour_proper (n : ℕ) {u v : Fin (n + 1)}
    (huv : (SimpleGraph.pathGraph (n + 1)).Adj u v) :
    pathColour n u ≠ pathColour n v := by
  rw [SimpleGraph.pathGraph_adj] at huv
  rcases huv with h | h
  · unfold pathColour
    have hv : v.val % 2 = (u.val % 2 + 1) % 2 := by
      rw [← h, Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
    · rw [hu] at hv
      simp [hu, hv]
    · rw [hu] at hv
      simp [hu, hv]
  · unfold pathColour
    have hu : u.val % 2 = (v.val % 2 + 1) % 2 := by
      rw [← h, Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one v.val with hv | hv
    · rw [hv] at hu
      simp [hu, hv]
    · rw [hv] at hu
      simp [hu, hv]

lemma pathColour_succ (n : ℕ) (i : Fin n) :
    pathColour n i.succ = !pathColour n i.castSucc := by
  have hadj : (SimpleGraph.pathGraph (n + 1)).Adj i.castSucc i.succ := by
    rw [SimpleGraph.pathGraph_adj]
    simp
  have h := pathColour_proper n hadj
  cases hc : pathColour n i.castSucc <;> cases hs : pathColour n i.succ <;> simp_all

/-- The number of vertices of the path with a given value is either zero or one. -/
lemma card_fin_val_eq (m k : ℕ) :
    (Finset.univ.filter (fun j : Fin m => j.val = k)).card = if k < m then 1 else 0 := by
  classical
  split_ifs with hk
  · rw [Finset.card_eq_one]
    refine ⟨⟨k, hk⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      exact Fin.ext hj
    · intro hj
      subst hj
      rfl
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hk (hj ▸ j.isLt)

/-- The degree of a vertex of the path graph: one for each existing neighbour
direction. -/
lemma deg_pathGraph (n : ℕ) (i : Fin (n + 1)) :
    deg (SimpleGraph.pathGraph (n + 1)) i =
      (if i.val = 0 then 0 else 1) + (if i.val = n then 0 else 1) := by
  classical
  rw [deg]
  have hnbrs : nbrs (SimpleGraph.pathGraph (n + 1)) i =
      Finset.univ.filter
        (fun j : Fin (n + 1) => (SimpleGraph.pathGraph (n + 1)).Adj i j) := by
    ext j
    simp [nbrs]
  rw [hnbrs]
  have hne : (Finset.univ.filter
      (fun j : Fin (n + 1) => (SimpleGraph.pathGraph (n + 1)).Adj i j)) =
      (Finset.univ.filter (fun j : Fin (n + 1) => i.val + 1 = j.val)) ∪
      (Finset.univ.filter (fun j : Fin (n + 1) => j.val + 1 = i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      SimpleGraph.pathGraph_adj]
  rw [hne, Finset.card_union_of_disjoint]
  · have hup : (Finset.univ.filter (fun j : Fin (n + 1) => i.val + 1 = j.val)).card =
        if i.val + 1 < n + 1 then 1 else 0 := by
      simpa [eq_comm] using card_fin_val_eq (n + 1) (i.val + 1)
    have hup' : (if i.val + 1 < n + 1 then 1 else 0) =
        if i.val = n then 0 else 1 := by
      have hi : i.val < n + 1 := i.isLt
      by_cases hn : i.val = n
      · have hlt : ¬ (i.val + 1 < n + 1) := by omega
        simp [hlt, hn]
      · have hlt : i.val + 1 < n + 1 := by omega
        simp [hlt, hn]
    have hdown : (Finset.univ.filter (fun j : Fin (n + 1) => j.val + 1 = i.val)).card =
        if i.val = 0 then 0 else 1 := by
      have hi : i.val < n + 1 := i.isLt
      by_cases h0 : i.val = 0
      · have hempty : (Finset.univ.filter
            (fun j : Fin (n + 1) => j.val + 1 = i.val)) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          omega
        rw [hempty]
        simp [h0]
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
        have hsub : (Finset.univ.filter (fun j : Fin (n + 1) => j.val + 1 = i.val)) =
            Finset.univ.filter (fun j : Fin (n + 1) => j.val = i.val - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            omega
          · intro hj
            omega
        rw [hsub, card_fin_val_eq (n + 1) (i.val - 1)]
        have hlt : i.val - 1 < n + 1 := by omega
        simp [h0, hlt]
    rw [hup, hup', hdown, add_comm]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    omega

/-- The tree weight on a path: the two endpoints contribute `deg(f 0)` and
`1`, and every internal vertex contributes an inverse degree. -/
lemma rawWeight_pathGraph (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (n : ℕ) (f : Fin (n + 1) → U) :
    rawWeight (SimpleGraph.pathGraph (n + 1)) B f =
      (deg B.G (f 0) : ℝ) *
        ∏ i : Fin n, (1 / (deg B.G (f (Fin.castSucc i))) : ℝ) := by
  classical
  cases n with
  | zero =>
      unfold rawWeight
      have hdeg : deg (SimpleGraph.pathGraph (0 + 1)) (0 : Fin (0 + 1)) = 0 := by
        rw [deg_pathGraph]
        simp
      simp [hdeg]
  | succ n =>
      unfold rawWeight
      rw [Fin.prod_univ_castSucc]
      have hlast : (deg B.G (f (Fin.last (n + 1))) : ℝ) ^
          ((1 : ℤ) - (deg (SimpleGraph.pathGraph (n + 1 + 1))
            (Fin.last (n + 1)) : ℤ)) = 1 := by
        have hdeg : deg (SimpleGraph.pathGraph (n + 1 + 1)) (Fin.last (n + 1)) = 1 := by
          rw [deg_pathGraph]
          simp
        rw [hdeg]
        norm_num
      rw [hlast, mul_one]
      rw [Fin.prod_univ_succ]
      have hf0 : (deg B.G (f (Fin.castSucc (0 : Fin (n + 1)))) : ℝ) ^
          ((1 : ℤ) - (deg (SimpleGraph.pathGraph (n + 1 + 1))
            (Fin.castSucc (0 : Fin (n + 1))) : ℤ)) = 1 := by
        have hdeg : deg (SimpleGraph.pathGraph (n + 1 + 1))
            (Fin.castSucc (0 : Fin (n + 1))) = 1 := by
          rw [deg_pathGraph]
          simp
        rw [hdeg]
        norm_num
      rw [hf0, one_mul]
      have hstep : ∀ j : Fin n,
          (deg B.G (f (Fin.castSucc j.succ)) : ℝ) ^
            ((1 : ℤ) - (deg (SimpleGraph.pathGraph (n + 1 + 1))
              (Fin.castSucc j.succ) : ℤ)) =
            (1 / (deg B.G (f (Fin.castSucc j.succ)) : ℝ)) := by
        intro j
        have hdeg : deg (SimpleGraph.pathGraph (n + 1 + 1))
            (Fin.castSucc j.succ) = 2 := by
          rw [deg_pathGraph]
          have hval : (Fin.castSucc j.succ : Fin (n + 1 + 1)).val = j.val + 1 := by
            simp
          rw [hval]
          have hj : j.val < n := j.isLt
          have hne0 : j.val + 1 ≠ 0 := by omega
          have hnen : j.val + 1 ≠ n + 1 := by omega
          have hjn : j.val ≠ n := by omega
          simp [hne0, hnen, hjn]
        rw [hdeg]
        have hexp : (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 := by norm_num
        rw [hexp, zpow_neg_one, one_div]
      rw [Finset.prod_congr rfl (fun j _ => hstep j)]
      rw [Fin.prod_univ_succ
        (f := fun i : Fin (n + 1) =>
          (1 / (deg B.G (f (Fin.castSucc i))) : ℝ))]
      have hf0eq : f (Fin.castSucc (0 : Fin (n + 1))) = f 0 := by
        rw [Fin.castSucc_zero]
      rw [hf0eq]
      have hne : (deg B.G (f 0) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hpos (f 0)))
      field_simp [hne]

/-- Every edge of the path joins two consecutive vertices. -/
lemma pathGraph_adj_exists (n : ℕ) {u v : Fin (n + 1)}
    (h : (SimpleGraph.pathGraph (n + 1)).Adj u v) :
    ∃ i : Fin n, (u = i.castSucc ∧ v = i.succ) ∨ (v = i.castSucc ∧ u = i.succ) := by
  rw [SimpleGraph.pathGraph_adj] at h
  rcases h with h | h
  · refine ⟨⟨u.val, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
    · apply Fin.ext
      simp
    · apply Fin.ext
      simp [h]
  · refine ⟨⟨v.val, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
    · apply Fin.ext
      simp
    · apply Fin.ext
      simp [h]

/-- A homomorphism on a path is determined by the colour of its first vertex
and by adjacency along consecutive vertices. -/
lemma isClassHom_of_colour_zero_and_adj (n : ℕ) (B : BipartiteHost U)
    (f : Fin (n + 1) → U)
    (hcol : B.colour (f 0) = pathColour n 0)
    (hadj : ∀ i : Fin n, B.G.Adj (f (Fin.castSucc i)) (f (Fin.succ i))) :
    IsClassHom (SimpleGraph.pathGraph (n + 1)) (pathColour n) B f := by
  constructor
  · intro j
    induction j using Fin.induction with
    | zero => simpa using hcol
    | succ i ih =>
        rw [B.adj_class_other (hadj i), ih, pathColour_succ]
  · intro u v huv
    rcases pathGraph_adj_exists n huv with ⟨i, h | h⟩
    · rw [h.1, h.2]
      exact hadj i
    · rw [h.1, h.2]
      exact (hadj i).symm

/-- The product of the random-walk transition weights along a path. -/
noncomputable def pathSeqWeight (B : BipartiteHost U) (n : ℕ)
    (f : Fin (n + 1) → U) : ℝ :=
  ∏ i : Fin n,
    (if B.G.Adj (f (Fin.castSucc i)) (f (Fin.succ i))
      then 1 / (deg B.G (f (Fin.castSucc i)) : ℝ) else 0)

lemma pathSeqWeight_snoc (B : BipartiteHost U) (n : ℕ)
    (f : Fin (n + 1) → U) (b : U) :
    pathSeqWeight B (n + 1) (Fin.snoc f b) =
      pathSeqWeight B n f *
        (if B.G.Adj (f (Fin.last n)) b then
          1 / (deg B.G (f (Fin.last n)) : ℝ) else 0) := by
  classical
  unfold pathSeqWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last]

/-- Sum of the path weights over all sequences with prescribed endpoints. -/
noncomputable def pathSum (B : BipartiteHost U) (n : ℕ) (a b : U) : ℝ :=
  ∑ f : Fin (n + 1) → U,
    if f 0 = a ∧ f (Fin.last n) = b then pathSeqWeight B n f else 0

lemma pathSum_succ_eq_sum (B : BipartiteHost U) (n : ℕ) (a b : U) :
    pathSum B (n + 1) a b =
      ∑ f : Fin (n + 1) → U,
        if f 0 = a then
          pathSeqWeight B n f *
            (if B.G.Adj (f (Fin.last n)) b then
              1 / (deg B.G (f (Fin.last n)) : ℝ) else 0)
        else 0 := by
  classical
  let e : (Fin (n + 1) → U) × U ≃ (Fin (n + 1 + 1) → U) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun g => (Fin.init g, g (Fin.last (n + 1)))
      left_inv := by
        intro p
        refine Prod.ext ?_ ?_
        · funext i
          simp [Fin.init]
        · simp
      right_inv := by
        intro g
        exact Fin.snoc_init_self g }
  let H : (Fin (n + 1 + 1) → U) → ℝ := fun g =>
    if g 0 = a ∧ g (Fin.last (n + 1)) = b then pathSeqWeight B (n + 1) g else 0
  have hsum : pathSum B (n + 1) a b = ∑ g, H g := rfl
  rw [hsum, ← Equiv.sum_comp e H, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hfa : f 0 = a
  · have hinner : ∀ c : U,
        H (e (f, c)) =
          if c = b then pathSeqWeight B (n + 1) (Fin.snoc f c) else 0 := by
      intro c
      simp [H, e, hfa, Fin.snoc_apply_zero, Fin.snoc_last]
    rw [Finset.sum_congr rfl (fun c _ => hinner c)]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [pathSeqWeight_snoc]
    simp [hfa]
  · have hinner : ∀ c : U, H (e (f, c)) = 0 := by
      intro c
      simp [H, e, hfa, Fin.snoc_apply_zero]
    rw [Finset.sum_congr rfl (fun c _ => hinner c)]
    simp [hfa]

lemma pathSum_succ (B : BipartiteHost U) (n : ℕ) (a b : U) :
    pathSum B (n + 1) a b =
      ∑ c : U, pathSum B n a c *
        (if B.G.Adj c b then 1 / (deg B.G c : ℝ) else 0) := by
  classical
  rw [pathSum_succ_eq_sum]
  unfold pathSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hfa : f 0 = a
  · rw [if_pos hfa]
    have hsum : (∑ c : U,
        (if f 0 = a ∧ f (Fin.last n) = c then pathSeqWeight B n f else 0) *
          (if B.G.Adj c b then 1 / (deg B.G c : ℝ) else 0)) =
        pathSeqWeight B n f *
          (if B.G.Adj (f (Fin.last n)) b then
            1 / (deg B.G (f (Fin.last n)) : ℝ) else 0) := by
      simp only [hfa, true_and]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    exact hsum.symm
  · rw [if_neg hfa]
    symm
    apply Finset.sum_eq_zero
    intro c _
    simp [hfa]

/-- The `n`-step random-walk mass is the sum of the path weights. -/
lemma hostWalk_mass_eq_pathSum (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (n : ℕ) (a b : U) :
    (hostWalk B hpos n a).mass b = pathSum B n a b := by
  classical
  induction n generalizing b with
  | zero =>
      have hwalk : (hostWalk B hpos 0 a).mass b = if b = a then 1 else 0 := by
        simp [hostWalk]
      have hsum : (∑ f : Fin 1 → U,
          if f 0 = a ∧ f (Fin.last 0) = b then pathSeqWeight B 0 f else 0)
          = if a = b then 1 else 0 := by
        let e1 : (Fin 1 → U) ≃ U := Equiv.funUnique (Fin 1) U
        have hlast : ∀ f : Fin 1 → U, f (Fin.last 0) = f 0 := by
          intro f
          congr 1
        calc
          (∑ f : Fin 1 → U,
              if f 0 = a ∧ f (Fin.last 0) = b then pathSeqWeight B 0 f else 0)
              = ∑ f : Fin 1 → U, if f 0 = a ∧ f 0 = b then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun f _ => ?_
                simp [pathSeqWeight, hlast f]
          _ = ∑ x : U, if x = a ∧ x = b then (1 : ℝ) else 0 := by
                refine Fintype.sum_equiv e1 _ _ ?_
                intro f
                simp [e1]
          _ = if a = b then 1 else 0 := by
                by_cases hab : a = b
                · subst hab
                  simp
                · have hzero : ∀ x : U, ¬ (x = a ∧ x = b) := by
                    intro x h
                    exact hab (h.1.symm.trans h.2)
                  simp [hab, hzero]
      rw [hwalk, pathSum, hsum]
      by_cases hab : a = b <;> simp [hab, eq_comm]
  | succ n ih =>
      rw [hostWalk_succ, FinProb.bind_apply]
      calc
        (∑ c : U, (hostWalk B hpos n a).mass c * (hostStep B hpos c).mass b)
            = ∑ c : U, pathSum B n a c *
                (if B.G.Adj c b then 1 / (deg B.G c : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [ih c, hostStep_apply]
        _ = pathSum B (n + 1) a b := by
              rw [pathSum_succ]

/-- The point mass of `treeHomLaw` on a path is the degree-weighted
random-walk mass. -/
lemma pathLaw_mass_eq (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (n : ℕ) (f : Fin (n + 1) → U) :
    (treeHomLaw (SimpleGraph.pathGraph (n + 1))
        (SimpleGraph.isTree_pathGraph_add_one n) (pathColour n)
        (pathColour_proper n) B hpos hE).mass f =
      (if B.colour (f 0) = pathColour n 0 then
          (deg B.G (f 0) : ℝ) / (ecard B.G : ℝ) else 0) *
        pathSeqWeight B n f := by
  classical
  by_cases hC : IsClassHom (SimpleGraph.pathGraph (n + 1)) (pathColour n) B f
  · have hcol0 : B.colour (f 0) = pathColour n 0 := hC.1 0
    have hseq : pathSeqWeight B n f =
        ∏ i : Fin n, (1 / (deg B.G (f (Fin.castSucc i))) : ℝ) := by
      unfold pathSeqWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      have hadj_i : (SimpleGraph.pathGraph (n + 1)).Adj
          (Fin.castSucc i) (Fin.succ i) := by
        rw [SimpleGraph.pathGraph_adj]
        simp
      rw [if_pos (hC.2 hadj_i)]
    have hone : treeHomMass (SimpleGraph.pathGraph (n + 1)) (pathColour n) B f =
        rawWeight (SimpleGraph.pathGraph (n + 1)) B f := by
      simp [treeHomMass, hC]
    change treeHomMass (SimpleGraph.pathGraph (n + 1)) (pathColour n) B f /
        (ecard B.G : ℝ) = _
    rw [hone, rawWeight_pathGraph B hpos n f, hseq, if_pos hcol0]
    ring
  · have hzero : treeHomMass (SimpleGraph.pathGraph (n + 1)) (pathColour n) B f = 0 := by
      simp [treeHomMass, hC]
    have hrhs : (if B.colour (f 0) = pathColour n 0 then
          (deg B.G (f 0) : ℝ) / (ecard B.G : ℝ) else 0) *
        pathSeqWeight B n f = 0 := by
      by_cases hcol : B.colour (f 0) = pathColour n 0
      · have hnotadj : ¬ ∀ i : Fin n,
            B.G.Adj (f (Fin.castSucc i)) (f (Fin.succ i)) := by
          intro hadj
          exact hC (isClassHom_of_colour_zero_and_adj n B f hcol hadj)
        push_neg at hnotadj
        obtain ⟨i, hi⟩ := hnotadj
        have hprod : pathSeqWeight B n f = 0 := by
          unfold pathSeqWeight
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp [hcol, hprod]
      · simp [hcol]
    change treeHomMass (SimpleGraph.pathGraph (n + 1)) (pathColour n) B f /
        (ecard B.G : ℝ) = _
    rw [hzero, hrhs]
    simp

/-- Endpoint law of the random tree homomorphism on a path: it is the
degree-weighted simple random walk of length `n`. -/
theorem pathLaw_endpoint (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) (n : ℕ) (a b : U) :
    (treeHomLaw (SimpleGraph.pathGraph (n + 1))
        (SimpleGraph.isTree_pathGraph_add_one n) (pathColour n)
        (pathColour_proper n) B hpos hE).prob
      (Finset.univ.filter (fun f : Fin (n + 1) → U =>
        f 0 = a ∧ f (Fin.last n) = b)) =
    (if B.colour a = pathColour n 0 then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) *
      (hostWalk B hpos n a).mass b := by
  classical
  unfold FinProb.prob
  have hmass : ∀ f : Fin (n + 1) → U,
      (treeHomLaw (SimpleGraph.pathGraph (n + 1))
          (SimpleGraph.isTree_pathGraph_add_one n) (pathColour n)
          (pathColour_proper n) B hpos hE).mass f =
        (if B.colour (f 0) = pathColour n 0 then
            (deg B.G (f 0) : ℝ) / (ecard B.G : ℝ) else 0) *
          pathSeqWeight B n f :=
    fun f => pathLaw_mass_eq B hpos hE n f
  calc
    (∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → U =>
        f 0 = a ∧ f (Fin.last n) = b),
        (treeHomLaw (SimpleGraph.pathGraph (n + 1))
          (SimpleGraph.isTree_pathGraph_add_one n) (pathColour n)
          (pathColour_proper n) B hpos hE).mass f)
        = ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → U =>
            f 0 = a ∧ f (Fin.last n) = b),
            (if B.colour (f 0) = pathColour n 0 then
                (deg B.G (f 0) : ℝ) / (ecard B.G : ℝ) else 0) *
              pathSeqWeight B n f := by
          refine Finset.sum_congr rfl fun f _ => ?_
          exact hmass f
    _ = (if B.colour a = pathColour n 0 then
            (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) *
          ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → U =>
            f 0 = a ∧ f (Fin.last n) = b), pathSeqWeight B n f := by
          have hfactor : ∀ f ∈ Finset.univ.filter
              (fun f : Fin (n + 1) → U => f 0 = a ∧ f (Fin.last n) = b),
              (if B.colour (f 0) = pathColour n 0 then
                  (deg B.G (f 0) : ℝ) / (ecard B.G : ℝ) else 0) *
                  pathSeqWeight B n f =
                (if B.colour a = pathColour n 0 then
                  (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) *
                  pathSeqWeight B n f := by
            intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            rw [hf.1]
          rw [Finset.sum_congr rfl hfactor]
          rw [← Finset.mul_sum]
    _ = (if B.colour a = pathColour n 0 then
            (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) *
          pathSum B n a b := by
          congr 1
          rw [pathSum, Finset.sum_filter]
    _ = (if B.colour a = pathColour n 0 then
            (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) *
          (hostWalk B hpos n a).mass b := by
          rw [← hostWalk_mass_eq_pathSum B hpos n a b]

lemma sum_pathStartWeight (B : BipartiteHost U) (hE : 0 < ecard B.G) (n : ℕ) :
    (∑ a : U, (if B.colour a = pathColour n 0 then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0)) = 1 := by
  classical
  have hsum : (∑ a : U, (if B.colour a = pathColour n 0 then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0)) =
      ∑ a ∈ Finset.univ.filter (fun a : U => B.colour a = pathColour n 0),
        (deg B.G a : ℝ) / (ecard B.G : ℝ) := by
    rw [Finset.sum_filter]
  have he : (ecard B.G : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hE)
  rw [hsum, ← Finset.sum_div]
  have hdeg : (∑ a ∈ Finset.univ.filter (fun a : U => B.colour a = pathColour n 0),
        (deg B.G a : ℝ)) = (ecard B.G : ℝ) := by
    exact_mod_cast (B.sum_deg_class (pathColour n 0))
  rw [hdeg, div_self he]

/-- For a path of positive length, the endpoints of a random tree homomorphism
collide with probability at most `κ / d`. -/
theorem pathLaw_collision_le (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v)
    (hE : 0 < ecard B.G) {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    {n : ℕ} (hnpos : 1 ≤ n) :
    (treeHomLaw (SimpleGraph.pathGraph (n + 1))
        (SimpleGraph.isTree_pathGraph_add_one n) (pathColour n)
        (pathColour_proper n) B hpos hE).prob
      (Finset.univ.filter (fun f : Fin (n + 1) → U =>
        f 0 = f (Fin.last n))) ≤
    κ / B.avgDegree := by
  classical
  let μ := treeHomLaw (SimpleGraph.pathGraph (n + 1))
    (SimpleGraph.isTree_pathGraph_add_one n) (pathColour n)
    (pathColour_proper n) B hpos hE
  let E : Finset (Fin (n + 1) → U) :=
    Finset.univ.filter (fun f : Fin (n + 1) → U => f 0 = f (Fin.last n))
  let Ea : U → Finset (Fin (n + 1) → U) := fun a =>
    Finset.univ.filter (fun f : Fin (n + 1) → U =>
      f 0 = a ∧ f (Fin.last n) = a)
  have hfiber := Finset.sum_fiberwise E (fun f : Fin (n + 1) → U => f 0)
    (fun f => μ.mass f)
  have hsum : (μ.prob E) = ∑ a : U, μ.prob (Ea a) := by
    rw [FinProb.prob, ← hfiber]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [FinProb.prob]
    congr 1
    ext f
    simp only [E, Ea, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfl, h0a⟩
      exact ⟨h0a, hfl.symm.trans h0a⟩
    · rintro ⟨h0a, hlast⟩
      exact ⟨h0a.trans hlast.symm, h0a⟩
  have hterm : ∀ a : U, μ.prob (Ea a) ≤
      (if B.colour a = pathColour n 0 then
          (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) * (κ / B.avgDegree) := by
    intro a
    have hpath := pathLaw_endpoint B hpos hE n a a
    have hwalk : (hostWalk B hpos n a).mass a ≤ κ / B.avgDegree :=
      hostWalk_mass_le B hpos hNr hn hnpos a a
    have hw : 0 ≤ (if B.colour a = pathColour n 0 then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) := by
      by_cases ha : B.colour a = pathColour n 0
      · simp only [if_pos ha]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · simp [ha]
    have hpath' : μ.prob (Ea a) =
        (if B.colour a = pathColour n 0 then
          (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) *
          (hostWalk B hpos n a).mass a := by
      simpa [μ, Ea] using hpath
    rw [hpath']
    exact mul_le_mul_of_nonneg_left hwalk hw
  calc
    μ.prob E = ∑ a : U, μ.prob (Ea a) := hsum
    _ ≤ ∑ a : U, (if B.colour a = pathColour n 0 then
          (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0) * (κ / B.avgDegree) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = (∑ a : U, (if B.colour a = pathColour n 0 then
          (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0)) * (κ / B.avgDegree) := by
        rw [Finset.sum_mul]
    _ = κ / B.avgDegree := by
        rw [sum_pathStartWeight B hE n, one_mul]

end LeafCondition
