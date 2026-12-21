import LeafCondition.TreeRestrict
import LeafCondition.TreeSplit
import LeafCondition.ProbExtra
import Mathlib

/-!
# The law on a single edge

For an edge `uy` in a tree, the conditional law of `X_y` given `X_u=a` is
uniform on the neighbourhood of `a`.  We prove this by restricting the
tree-homomorphism law to the two-vertex induced subtree `{u,y}`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The map on an edge with values `a` at `u` and `b` elsewhere. -/
noncomputable def edgeMap (S : Finset W) (u : W) (a b : V) : ↥(S : Set W) → V :=
  fun x => if x.1 = u then a else b

lemma deg_induce_pair_eq_one (H : SimpleGraph W) {u y : W} (huy : H.Adj u y)
    (x : ↥(({u, y} : Finset W) : Set W)) :
    deg (H.induce (({u, y} : Finset W) : Set W)) x = 1 := by
  classical
  have hx : x.1 = u ∨ x.1 = y := by
    have hx' : x.1 ∈ (({u, y} : Finset W) : Set W) := x.2
    simpa using hx'
  rcases hx with hx | hx
  · let ue : ↥(({u, y} : Finset W) : Set W) := ⟨u, by simp⟩
    have hxeq : x = ue := Subtype.ext hx
    subst x
    have hset : nbrs (H.induce (({u, y} : Finset W) : Set W)) ue =
        {⟨y, by simp⟩} := by
      ext z
      rw [mem_nbrs]
      constructor
      · intro hz
        rw [Finset.mem_singleton]
        have hzmem : z.1 = u ∨ z.1 = y := by
          have hz' : z.1 ∈ (({u, y} : Finset W) : Set W) := z.2
          simpa using hz'
        rcases hzmem with hzu | hzy
        · exfalso
          have hzu' : z = ue := Subtype.ext hzu
          subst z
          exact hz.ne rfl
        · exact Subtype.ext hzy
      · intro hz
        rw [Finset.mem_singleton] at hz
        subst z
        exact huy
    rw [deg, hset, Finset.card_singleton]
  · let ye : ↥(({u, y} : Finset W) : Set W) := ⟨y, by simp⟩
    have hxeq : x = ye := Subtype.ext hx
    subst x
    have hset : nbrs (H.induce (({u, y} : Finset W) : Set W)) ye =
        {⟨u, by simp⟩} := by
      ext z
      rw [mem_nbrs]
      constructor
      · intro hz
        rw [Finset.mem_singleton]
        have hzmem : z.1 = u ∨ z.1 = y := by
          have hz' : z.1 ∈ (({u, y} : Finset W) : Set W) := z.2
          simpa using hz'
        rcases hzmem with hzu | hzy
        · exact Subtype.ext hzu
        · exfalso
          have hzy' : z = ye := Subtype.ext hzy
          subst z
          exact hz.ne rfl
      · intro hz
        rw [Finset.mem_singleton] at hz
        subst z
        exact huy.symm
    rw [deg, hset, Finset.card_singleton]

lemma coe_pair_finset (u y : W) :
    (({u, y} : Finset W) : Set W) = ({u, y} : Set W) := by
  ext x
  simp

lemma bool_eq_of_ne_of_ne {x y z : Bool} (hzx : z ≠ x) (hxy : x ≠ y) :
    z = y := by
  cases x <;> cases y <;> cases z <;> simp_all

lemma preconnected_induce_pair_finset (H : SimpleGraph W) {u y : W} (huy : H.Adj u y) :
    (H.induce (({u, y} : Finset W) : Set W)).Preconnected := by
  classical
  let P : SimpleGraph ↥(({u, y} : Finset W) : Set W) :=
    H.induce (({u, y} : Finset W) : Set W)
  let ue : ↥(({u, y} : Finset W) : Set W) := ⟨u, by simp⟩
  let ye : ↥(({u, y} : Finset W) : Set W) := ⟨y, by simp⟩
  have hmem : ∀ x : ↥(({u, y} : Finset W) : Set W), x = ue ∨ x = ye := by
    intro x
    have hx : x.1 = u ∨ x.1 = y := by
      have hx' : x.1 ∈ (({u, y} : Finset W) : Set W) := x.2
      simpa using hx'
    rcases hx with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  intro x z
  rcases hmem x with rfl | rfl <;> rcases hmem z with rfl | rfl
  · exact ⟨SimpleGraph.Walk.nil⟩
  · have hadj : P.Adj ue ye := by simpa [P, ue, ye] using huy
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
  · have hadj : P.Adj ye ue := by simpa [P, ue, ye] using huy.symm
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.nil⟩

lemma isClassHom_edgeMap_iff (H : SimpleGraph W) (colH : W → Bool)
    (B : BipartiteHost V) {u y : W} (huy : H.Adj u y) (a b : V) :
    IsClassHom (H.induce (({u, y} : Finset W) : Set W))
      (fun x : ↥(({u, y} : Finset W) : Set W) => colH x.1) B
      (edgeMap ({u, y} : Finset W) u a b) ↔
    B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y := by
  classical
  let ue : ↥(({u, y} : Finset W) : Set W) := ⟨u, by simp⟩
  let ye : ↥(({u, y} : Finset W) : Set W) := ⟨y, by simp⟩
  have huyne : y ≠ u := huy.ne.symm
  have hem_u : edgeMap ({u, y} : Finset W) u a b ue = a := by
    simp [edgeMap, ue]
  have hem_y : edgeMap ({u, y} : Finset W) u a b ye = b := by
    simp [edgeMap, ye, huyne]
  constructor
  · intro hc
    refine ⟨?_, ?_, ?_⟩
    · have := hc.2 (show (H.induce (({u, y} : Finset W) : Set W)).Adj ue ye from huy)
      simpa [hem_u, hem_y] using this
    · simpa [hem_u] using hc.1 ue
    · simpa [hem_y] using hc.1 ye
  · rintro ⟨hadj, hcolu, hcoly⟩
    constructor
    · intro x
      have hx : x.1 = u ∨ x.1 = y := by
        have hx' : x.1 ∈ (({u, y} : Finset W) : Set W) := x.2
        simpa using hx'
      rcases hx with hx | hx
      · have hx' : x = ue := Subtype.ext hx
        subst x
        simpa [hem_u] using hcolu
      · have hx' : x = ye := Subtype.ext hx
        subst x
        simpa [hem_y] using hcoly
    · intro x1 x2 hx12
      have hx1 : x1.1 = u ∨ x1.1 = y := by
        have h' : x1.1 ∈ (({u, y} : Finset W) : Set W) := x1.2
        simpa using h'
      have hx2 : x2.1 = u ∨ x2.1 = y := by
        have h' : x2.1 ∈ (({u, y} : Finset W) : Set W) := x2.2
        simpa using h'
      have hne : x1.1 ≠ x2.1 := by
        intro h
        apply hx12.ne
        exact Subtype.ext h
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have hx1' : x1 = ue := Subtype.ext h1
        have hx2' : x2 = ye := Subtype.ext h2
        subst x1
        subst x2
        simpa [hem_u, hem_y] using hadj
      · have hx1' : x1 = ye := Subtype.ext h1
        have hx2' : x2 = ue := Subtype.ext h2
        subst x1
        subst x2
        simpa [hem_u, hem_y] using hadj.symm
      · exact (hne (h1.trans h2.symm)).elim

theorem treeHomLaw_edge_pair_mass (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {u y : W} (huy : H.Adj u y) (a b : V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter (fun f : W → V => f u = a ∧ f y = b)) =
      if B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y then
        1 / (ecard B.G : ℝ) else 0 := by
  classical
  let ue : ↥(({u, y} : Finset W) : Set W) := ⟨u, by simp⟩
  let ye : ↥(({u, y} : Finset W) : Set W) := ⟨y, by simp⟩
  let H_e : SimpleGraph ↥(({u, y} : Finset W) : Set W) :=
    H.induce (({u, y} : Finset W) : Set W)
  let col_e : ↥(({u, y} : Finset W) : Set W) → Bool := fun x => colH x.1
  have hcol_e : ∀ {x y : ↥(({u, y} : Finset W) : Set W)}, H_e.Adj x y →
      col_e x ≠ col_e y := by
    intro x y hxy
    exact hcolH hxy
  have hH_e : H_e.IsTree := by
    dsimp [H_e]
    haveI : Nonempty ↥(({u, y} : Finset W) : Set W) :=
      ⟨⟨u, by simp⟩⟩
    exact ⟨⟨preconnected_induce_pair_finset H huy⟩, hH.isAcyclic.induce _⟩
  let μ_H := treeHomLaw H hH colH hcolH B hpos hE
  let μ_e := treeHomLaw H_e hH_e col_e hcol_e B hpos hE
  let F : Finset (W → V) :=
    Finset.univ.filter (fun f : W → V => f u = a ∧ f y = b)
  let T : Finset (↥(({u, y} : Finset W) : Set W) → V) :=
    Finset.univ.filter (fun g : ↥(({u, y} : Finset W) : Set W) → V =>
      g ue = a ∧ g ye = b)
  let r : (W → V) → (↥(({u, y} : Finset W) : Set W) → V) :=
    fun f x => f x.1
  have hH_e' : (H.induce (({u, y} : Finset W) : Set W)).IsTree := hH_e
  have hmap : μ_H.map r =
      treeHomLaw (H.induce (({u, y} : Finset W) : Set W)) hH_e'
        (fun x : ↥(({u, y} : Finset W) : Set W) => colH x.1)
        (by intro x y hxy; exact hcolH hxy) B hpos hE := by
    exact treeHomLaw_map_induce H hH colH hcolH B hpos hE ({u, y} : Finset W) hH_e'
  have hF : F = Finset.univ.filter (fun f : W → V => r f ∈ T) := by
    ext f
    simp only [F, T, r, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hy⟩
      exact ⟨by simpa [ue] using hu, by simpa [ye] using hy⟩
    · rintro ⟨hu, hy⟩
      exact ⟨by simpa [ue] using hu, by simpa [ye] using hy⟩
  have hT : T = {edgeMap ({u, y} : Finset W) u a b} := by
    ext g
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hg
      funext x
      have hx : x.1 = u ∨ x.1 = y := by
        have hx' : x.1 ∈ (({u, y} : Finset W) : Set W) := x.2
        simpa using hx'
      rcases hx with hx | hx
      · have hx' : x = ue := Subtype.ext hx
        subst x
        have hem : edgeMap ({u, y} : Finset W) u a b ue = a := by
          simp [edgeMap, ue]
        rw [hem]
        simpa [ue] using hg.1
      · have hx' : x = ye := Subtype.ext hx
        subst x
        have hem : edgeMap ({u, y} : Finset W) u a b ye = b := by
          simp [edgeMap, ye, huy.ne.symm]
        rw [hem]
        simpa [ye] using hg.2
    · intro hg
      subst g
      constructor
      · have hem : edgeMap ({u, y} : Finset W) u a b ue = a := by
          simp [edgeMap, ue]
        simpa [hem]
      · have hem : edgeMap ({u, y} : Finset W) u a b ye = b := by
          simp [edgeMap, ye, huy.ne.symm]
        simpa [hem]
  have hraw : rawWeight H_e B (edgeMap ({u, y} : Finset W) u a b) = 1 := by
    unfold rawWeight
    refine Finset.prod_eq_one fun x _ => ?_
    have hd : deg H_e x = 1 := by
      simpa [H_e] using deg_induce_pair_eq_one H huy x
    rw [hd]
    simp
  have hmass : μ_e.mass (edgeMap ({u, y} : Finset W) u a b) =
      if IsClassHom H_e col_e B (edgeMap ({u, y} : Finset W) u a b) then
        1 / (ecard B.G : ℝ) else 0 := by
    change (treeHomLaw H_e hH_e col_e hcol_e B hpos hE).mass
      (edgeMap ({u, y} : Finset W) u a b) = _
    unfold treeHomLaw treeHomMass
    by_cases hc : IsClassHom H_e col_e B (edgeMap ({u, y} : Finset W) u a b)
    · simp [hc, hraw]
    · simp [hc]
  have hclass := isClassHom_edgeMap_iff H colH B huy a b
  calc
    μ_H.prob F = μ_H.prob (Finset.univ.filter (fun f : W → V => r f ∈ T)) := by
      rw [hF]
    _ = (μ_H.map r).prob T := (FinProb.prob_map μ_H r T).symm
    _ = (treeHomLaw (H.induce (({u, y} : Finset W) : Set W)) hH_e'
          (fun x : ↥(({u, y} : Finset W) : Set W) => colH x.1)
          (by intro x y hxy; exact hcolH hxy) B hpos hE).prob T := by
        rw [hmap]
    _ = μ_e.prob T := rfl
    _ = μ_e.mass (edgeMap ({u, y} : Finset W) u a b) := by
        rw [hT, FinProb.prob, Finset.sum_singleton]
    _ = if B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y then
          1 / (ecard B.G : ℝ) else 0 := by
        rw [hmass, hclass]
        simp

theorem treeHomLaw_edge_marginal (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {u y : W} (huy : H.Adj u y) (a : V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter (fun f : W → V => f u = a)) =
      if B.colour a = colH u then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0 := by
  classical
  let μ := treeHomLaw H hH colH hcolH B hpos hE
  have hsum : (∑ b : V, μ.prob (Finset.univ.filter (fun f : W → V =>
        f u = a ∧ f y = b))) =
      μ.prob (Finset.univ.filter (fun f : W → V => f u = a)) := by
    unfold FinProb.prob
    have hfiber := Finset.sum_fiberwise
      (s := (Finset.univ : Finset (W → V)))
      (g := fun f : W → V => f y)
      (f := fun f : W → V => if f u = a then μ.mass f else 0)
    have hLHS : (∑ b : V, ∑ f ∈ Finset.univ.filter
          (fun f : W → V => f u = a ∧ f y = b), μ.mass f) =
        ∑ b : V, ∑ f ∈ Finset.univ.filter (fun f : W → V => f y = b),
          (if f u = a then μ.mass f else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hLHS, hfiber]
    rw [Finset.sum_filter]
  have hpair : ∀ b : V,
      μ.prob (Finset.univ.filter (fun f : W → V => f u = a ∧ f y = b)) =
        if B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y then
          1 / (ecard B.G : ℝ) else 0 := by
    intro b
    exact treeHomLaw_edge_pair_mass H hH colH hcolH B hpos hE huy a b
  rw [← hsum]
  simp_rw [hpair]
  by_cases hcol : B.colour a = colH u
  · rw [if_pos hcol]
    have hsum_cond : (∑ b : V,
        if B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y then
          1 / (ecard B.G : ℝ) else 0) =
        ∑ b : V, if B.G.Adj a b then 1 / (ecard B.G : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : B.G.Adj a b
      · have hcb : B.colour b = colH y := by
          apply bool_eq_of_ne_of_ne (x := B.colour a) (y := colH y) (z := B.colour b)
          · intro hba
            exact (B.proper hab) hba.symm
          · rw [hcol]
            exact hcolH huy
        rw [if_pos ⟨hab, hcol, hcb⟩, if_pos hab]
      · have hnot : ¬ (B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y) := by
          rintro ⟨hab', _, _⟩
          exact hab hab'
        rw [if_neg hnot, if_neg hab]
    rw [hsum_cond]
    have hsum_adj : (∑ b : V, if B.G.Adj a b then 1 / (ecard B.G : ℝ) else 0) =
        (deg B.G a : ℝ) * (1 / (ecard B.G : ℝ)) := by
      simpa [SimpleGraph.adj_comm] using
        (sum_ite_adj B a (1 / (ecard B.G : ℝ)))
    rw [hsum_adj]
    have he : (ecard B.G : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hE)
    field_simp [he]
  · rw [if_neg hcol]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    rintro ⟨_, hca, _⟩
    exact hcol hca

theorem treeHomLaw_edge_cond (H : SimpleGraph W) (hH : H.IsTree)
    (colH : W → Bool) (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    {u y : W} (huy : H.Adj u y) (a b : V) :
    (treeHomLaw H hH colH hcolH B hpos hE).prob
        (Finset.univ.filter (fun f : W → V => f u = a ∧ f y = b)) =
      (treeHomLaw H hH colH hcolH B hpos hE).prob
          (Finset.univ.filter (fun f : W → V => f u = a)) *
        (if B.G.Adj a b then 1 / (deg B.G a : ℝ) else 0) := by
  classical
  let μ := treeHomLaw H hH colH hcolH B hpos hE
  let d : ℕ := deg B.G a
  let e : ℕ := ecard B.G
  have hpair := treeHomLaw_edge_pair_mass H hH colH hcolH B hpos hE huy a b
  have hmarg := treeHomLaw_edge_marginal H hH colH hcolH B hpos hE huy a
  have hpair' : μ.prob (Finset.univ.filter (fun f : W → V => f u = a ∧ f y = b)) =
      if B.G.Adj a b ∧ B.colour a = colH u ∧ B.colour b = colH y then
        1 / (ecard B.G : ℝ) else 0 := by
    simpa [μ] using hpair
  have hmarg' : μ.prob (Finset.univ.filter (fun f : W → V => f u = a)) =
      if B.colour a = colH u then
        (deg B.G a : ℝ) / (ecard B.G : ℝ) else 0 := by
    simpa [μ] using hmarg
  rw [hpair', hmarg']
  by_cases hcol : B.colour a = colH u
  · by_cases hab : B.G.Adj a b
    · have hcb : B.colour b = colH y := by
        apply bool_eq_of_ne_of_ne (x := B.colour a) (y := colH y) (z := B.colour b)
        · intro hba
          exact (B.proper hab) hba.symm
        · rw [hcol]
          exact hcolH huy
      rw [if_pos ⟨hab, hcol, hcb⟩, if_pos hcol, if_pos hab]
      have hd : (deg B.G a : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hpos a))
      have he : (ecard B.G : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hE)
      field_simp [hd, he]
    · rw [if_neg (by rintro ⟨hab', _, _⟩; exact hab hab'), if_pos hcol,
        if_neg hab]
      ring
  · rw [if_neg (by rintro ⟨_, hca, _⟩; exact hcol hca), if_neg hcol]
    ring

end LeafCondition
