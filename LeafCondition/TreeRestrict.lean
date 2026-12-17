import LeafCondition.TreeLaw
import Mathlib

/-!
# Restriction of the random tree-homomorphism law

This file formalises Lemma 2.4(iii) of the paper: the restriction of a random
tree homomorphism to a connected induced subtree is again a random tree
homomorphism with the same atom formula.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

@[simp] lemma leafSplitEquiv_apply' (l : W) (f : W → V) :
    (leafSplitEquiv (V := V) l) f =
      ((fun w : ↥({l}ᶜ : Set W) => f w.1), f l) := rfl

/-- An adjacency-preserving bijection preserves degrees. -/
lemma deg_equiv {W' : Type*} [Fintype W'] [DecidableEq W']
    (e : W ≃ W') {H : SimpleGraph W} {H' : SimpleGraph W'}
    (he : ∀ u v : W, H'.Adj (e u) (e v) ↔ H.Adj u v) (w : W) :
    deg H' (e w) = deg H w := by
  classical
  unfold deg
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    have hx' : H'.Adj (e w) x := mem_nbrs.mp hx
    have hx'' : H'.Adj (e w) (e (e.symm x)) := by simpa using hx'
    exact mem_nbrs.mpr ((he w (e.symm x)).mp hx'')
  · intro x₁ _ x₂ _ h
    simpa using congrArg e h
  · intro y hy
    refine ⟨e y, ?_, by simp⟩
    exact mem_nbrs.mpr ((he w y).mpr (mem_nbrs.mp hy))

/-- The weight and class-homomorphism conditions are invariant under a
coloured graph isomorphism. -/
lemma treeHomMass_iso {W' : Type*} [Fintype W'] [DecidableEq W']
    (e : W ≃ W') (H : SimpleGraph W) (H' : SimpleGraph W')
    (he : ∀ u v : W, H'.Adj (e u) (e v) ↔ H.Adj u v)
    (colH : W → Bool) (colH' : W' → Bool)
    (hcol : ∀ w : W, colH' (e w) = colH w)
    (B : BipartiteHost V) (f : W → V) :
    treeHomMass H colH B f =
      treeHomMass H' colH' B (fun x : W' => f (e.symm x)) := by
  classical
  let g : W' → V := fun x => f (e.symm x)
  have hclass : IsClassHom H colH B f ↔ IsClassHom H' colH' B g := by
    constructor
    · intro hf
      constructor
      · intro x
        have hx := hf.1 (e.symm x)
        have hcolx : colH' x = colH (e.symm x) := by
          simpa using hcol (e.symm x)
        simpa [g, hcolx] using hx
      · intro x y hxy
        have hxy' : H.Adj (e.symm x) (e.symm y) := by
          apply (he (e.symm x) (e.symm y)).mp
          simpa using hxy
        have := hf.2 hxy'
        simpa [g] using this
    · intro hg
      constructor
      · intro w
        have hw := hg.1 (e w)
        have hcolw := hcol w
        simpa [g, hcolw] using hw
      · intro u v huv
        have huv' : H'.Adj (e u) (e v) := (he u v).mpr huv
        have := hg.2 huv'
        simpa [g] using this
  have hdeg : ∀ w : W, deg H' (e w) = deg H w := fun w => deg_equiv e he w
  have hraw : rawWeight H B f = rawWeight H' B g := by
    unfold rawWeight
    exact Fintype.prod_equiv e
      (fun w : W => (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ)))
      (fun x : W' => (deg B.G (g x) : ℝ) ^ ((1 : ℤ) - (deg H' x : ℤ)))
      (by
        intro w
        simp [g, hdeg w])
  change treeHomMass H colH B f = treeHomMass H' colH' B g
  by_cases hf : IsClassHom H colH B f
  · have hg : IsClassHom H' colH' B g := hclass.mp hf
    simp [treeHomMass, hf, hg, hraw]
  · have hg : ¬ IsClassHom H' colH' B g := fun h => hf (hclass.mpr h)
    simp [treeHomMass, hf, hg]

/-- A proper connected induced subtree of a finite tree misses at least one
leaf of the ambient tree. -/
lemma exists_leaf_not_mem_of_isTree
    (H : SimpleGraph W) (hH : H.IsTree) (S : Finset W)
    (hS : (H.induce (S : Set W)).IsTree) (hproper : ∃ w : W, w ∉ S) :
    ∃ l : W, l ∉ S ∧ H.degree l = 1 := by
  classical
  obtain ⟨s, hs⟩ := hS.connected.nonempty
  let T : Finset W := Finset.univ.filter (fun w : W => w ∉ S)
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hproper
    exact ⟨x, by simp [T, hx]⟩
  obtain ⟨l, hlT, hmax⟩ :=
    Finset.exists_max_image T (fun w : W => H.dist s w) hTne
  have hlS : l ∉ S := by simpa [T] using hlT
  have hmax' : ∀ w : W, w ∉ S → H.dist s w ≤ H.dist s l := by
    intro w hw
    exact hmax w (by simp [T, hw])
  have hls : l ≠ s := by
    intro h
    apply hlS
    rw [h]
    exact hs
  obtain ⟨p, hp, hp_len⟩ := hH.connected.exists_path_of_dist s l
  have hDpos : 0 < H.dist s l :=
    (hH.connected s l).pos_dist_of_ne hls.symm
  have hp_nonnil : ¬ p.Nil := by
    intro hnil
    have h0 : p.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
    rw [hp_len] at h0
    omega
  let p1 : W := p.penultimate
  have hp1_adj : H.Adj l p1 := (p.adj_penultimate hp_nonnil).symm
  refine ⟨l, hlS, ?_⟩
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨p1, hp1_adj, ?_⟩
  intro y hy
  have hD : H.dist s l = H.dist s y + 1 ∨ H.dist s y = H.dist s l + 1 :=
    hH.dist_eq_dist_add_one_of_adj s hy
  have hy_dist : H.dist s y = H.dist s l - 1 := by
    rcases hD with h | h
    · omega
    · exfalso
      by_cases hyS : y ∈ S
      · obtain ⟨q, hq⟩ := hS.connected.exists_isPath ⟨s, hs⟩ ⟨y, hyS⟩
        let f : (H.induce (S : Set W)) →g H :=
          { toFun := Subtype.val
            map_rel' := by intro u v huv; exact huv }
        let r : H.Walk s y := q.map f
        have hr : r.IsPath := hq.map (f := f) Subtype.val_injective
        have hr_support : ∀ x ∈ r.support, x ∈ S := by
          intro x hx
          have hx' : x ∈ r.support := hx
          dsimp [r] at hx'
          rw [SimpleGraph.Walk.support_map] at hx'
          rcases List.mem_map.mp hx' with ⟨z, _, hzx⟩
          rw [← hzx]
          exact z.2
        have hl_not : l ∉ r.support := fun hmem => hlS (hr_support l hmem)
        have hconcat_path : (r.concat hy.symm).IsPath :=
          hr.concat hl_not hy.symm
        have hp_eq : p = r.concat hy.symm :=
          (hH.existsUnique_path s l).unique hp hconcat_path
        have hlen : p.length = (r.concat hy.symm).length :=
          congrArg SimpleGraph.Walk.length hp_eq
        rw [hp_len, SimpleGraph.Walk.length_concat] at hlen
        have hdist_le : H.dist s y ≤ r.length := SimpleGraph.dist_le r
        omega
      · exact absurd (hmax' y hyS) (by omega)
  -- Show that `y` is the penultimate vertex of the shortest path `p`.
  have hnot_support :
      ∀ qy : H.Walk s y, qy.IsPath → qy.length = H.dist s y →
        l ∉ qy.support := by
    intro qy _ hqy_len hmem
    obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
    have hpref : H.dist s l ≤ i := by
      have hdist := SimpleGraph.dist_le (qy.take i)
      have hlen_take : (qy.take i).length = i := by
        rw [SimpleGraph.Walk.take_length, min_eq_left hile]
      simpa [hi, hlen_take] using hdist
    have hile' : i ≤ H.dist s y := by
      rw [← hqy_len]
      exact hile
    omega
  obtain ⟨qy, hqy, hqy_len⟩ := hH.connected.exists_path_of_dist s y
  have hl_not_mem : l ∉ qy.support := hnot_support qy hqy hqy_len
  have hqy_concat : (qy.concat hy.symm).IsPath :=
    hqy.concat hl_not_mem hy.symm
  have hp_eq : p = qy.concat hy.symm :=
    (hH.existsUnique_path s l).unique hp hqy_concat
  have hpen : p1 = y := by
    have := congrArg SimpleGraph.Walk.penultimate hp_eq
    simpa [p1, SimpleGraph.Walk.penultimate_concat] using this
  exact hpen.symm

/-- Summing the mass over the arbitrary image of a leaf gives the mass on the
tree with that leaf deleted. -/
lemma sum_treeHomMass_extendLeaf
    (H : SimpleGraph W) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) {l p : W}
    (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (hdeg_l : deg H l = 1) (h : ↥({l}ᶜ : Set W) → V) :
    (∑ b : V, treeHomMass H colH B (extendLeafFun l h b)) =
      treeHomMass (H.induce ({l}ᶜ : Set W))
        (fun x : ↥({l}ᶜ : Set W) => colH x.1) B h := by
  classical
  let H' : SimpleGraph ↥({l}ᶜ : Set W) := H.induce ({l}ᶜ : Set W)
  let colH' : ↥({l}ᶜ : Set W) → Bool := fun x => colH x.1
  let p' : ↥({l}ᶜ : Set W) := ⟨p, by simpa using hp_adj.ne.symm⟩
  change (∑ b : V, treeHomMass H colH B (extendLeafFun l h b)) =
    treeHomMass H' colH' B h
  by_cases hC : IsClassHom H' colH' B h
  · have hterm : ∀ b : V, treeHomMass H colH B (extendLeafFun l h b) =
        if B.G.Adj b (h p') then rawWeight H' B h / (deg B.G (h p') : ℝ) else 0 := by
      intro b
      have hcond : IsClassHom H colH B (extendLeafFun l h b) ↔ B.G.Adj b (h p') := by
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
      have hw := rawWeight_leaf_eq H B hdeg_l hp_adj hp_unique (extendLeafFun l h b) hppos
      have hraw : rawWeight H B (extendLeafFun l h b) =
          rawWeight H' B h / (deg B.G (h p') : ℝ) := by
        rw [hw, hext, hgp]
      by_cases hadj : B.G.Adj b (h p')
      · have hc : IsClassHom H colH B (extendLeafFun l h b) := hcond.mpr hadj
        simp [treeHomMass, hc, hraw, hadj]
      · have hc : ¬ IsClassHom H colH B (extendLeafFun l h b) := by
          intro hh
          exact hadj (hcond.mp hh)
        simp [treeHomMass, hc, hadj]
    calc
      (∑ b : V, treeHomMass H colH B (extendLeafFun l h b))
          = ∑ b : V, (if B.G.Adj b (h p') then
              rawWeight H' B h / (deg B.G (h p') : ℝ) else 0) := by
            exact Finset.sum_congr rfl fun b _ => hterm b
      _ = (deg B.G (h p') : ℝ) * (rawWeight H' B h / (deg B.G (h p') : ℝ)) :=
            sum_ite_adj B (h p') _
      _ = rawWeight H' B h := by
            have hne : (deg B.G (h p') : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.ne_of_gt (hpos (h p')))
            field_simp [hne]
      _ = treeHomMass H' colH' B h := by
            simp [treeHomMass, hC]
  · have hterm : ∀ b : V, treeHomMass H colH B (extendLeafFun l h b) = 0 := by
      intro b
      have hnot : ¬ IsClassHom H colH B (extendLeafFun l h b) := by
        intro hh
        exact hC ((isClassHom_extend_iff H colH hcolH B hp_adj hp_unique h b).mp hh).1
      simp [treeHomMass, hnot]
    rw [Finset.sum_eq_zero (fun b _ => hterm b)]
    simp [treeHomMass, hC]

/-- Extension sums of the tree-homomorphism mass depend only on the connected
induced subtree. -/
theorem sum_restrict_treeHomMass (V : Type*) [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (W : Type*) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W), H.IsTree →
      ∀ (colH : W → Bool),
        (∀ {u v : W}, H.Adj u v → colH u ≠ colH v) →
      ∀ (B : BipartiteHost V),
        (∀ v : V, 0 < deg B.G v) →
      ∀ (S : Finset W), (H.induce (S : Set W)).IsTree →
      ∀ (g : ↥(S : Set W) → V), Fintype.card W = n →
        (∑ f : W → V,
          if (fun x : ↥(S : Set W) => f x.1) = g then
            treeHomMass H colH B f else 0) =
          treeHomMass (H.induce (S : Set W))
            (fun x : ↥(S : Set W) => colH x.1) B g := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H hH colH hcolH B hpos S hS g hcardW
    by_cases hSuniv : S = Finset.univ
    · let e : ↥(S : Set W) ≃ W :=
        { toFun := Subtype.val
          invFun := fun w => ⟨w, by rw [hSuniv]; simp⟩
          left_inv := by intro x; rfl
          right_inv := by intro w; rfl }
      let f0 : W → V := fun w => g (e.symm w)
      have hf0 : (fun x : ↥(S : Set W) => f0 x.1) = g := by
        funext x
        apply congrArg g
        apply Subtype.ext
        rfl
      have hsingle : (∑ f : W → V,
          if (fun x : ↥(S : Set W) => f x.1) = g then
            treeHomMass H colH B f else 0) =
          treeHomMass H colH B f0 := by
        have hsingle' : (∑ f : W → V,
            if (fun x : ↥(S : Set W) => f x.1) = g then
              treeHomMass H colH B f else 0) =
            (if (fun x : ↥(S : Set W) => f0 x.1) = g then
              treeHomMass H colH B f0 else 0) := by
          apply Finset.sum_eq_single f0
          · intro f _ hfne
            have hnot : ¬ (fun x : ↥(S : Set W) => f x.1) = g := by
              intro hfg
              apply hfne
              funext w
              have := congrFun hfg (e.symm w)
              simpa [f0, e] using this
            rw [if_neg hnot]
          · intro hnot
            simp at hnot
        rw [hsingle', if_pos hf0]
      rw [hsingle]
      have htrans := treeHomMass_iso e (H.induce (S : Set W)) H
        (by intro u v; simp [e, SimpleGraph.induce])
        (fun x : ↥(S : Set W) => colH x.1) colH
        (by intro u; rfl) B g
      exact htrans.symm
    · have hproper : ∃ w : W, w ∉ S := by
        by_contra h
        apply hSuniv
        ext w
        simp only [Finset.mem_univ, iff_true]
        by_contra hw
        exact h ⟨w, hw⟩
      obtain ⟨l, hlS, hdl⟩ := exists_leaf_not_mem_of_isTree H hH S hS hproper
      have hdeg_l : deg H l = 1 := by
        rw [deg_eq_degree]
        exact hdl
      obtain ⟨p, hp_nbrs⟩ := Finset.card_eq_one.mp
        (show (nbrs H l).card = 1 from by simpa [deg] using hdeg_l)
      have hp_adj : H.Adj l p := by
        have hp_mem : p ∈ nbrs H l := by
          rw [hp_nbrs]
          simp
        exact mem_nbrs.mp hp_mem
      have hp_unique : ∀ x : W, H.Adj l x → x = p := by
        intro x hx
        have hxmem : x ∈ nbrs H l := mem_nbrs.mpr hx
        rw [hp_nbrs] at hxmem
        simpa using hxmem
      let W' : Type _ := ↥({l}ᶜ : Set W)
      let H' : SimpleGraph W' := H.induce ({l}ᶜ : Set W)
      let colH' : W' → Bool := fun x => colH x.1
      let S' : Finset W' := Finset.univ.filter (fun x : W' => x.1 ∈ S)
      let e : ↥(S : Set W) ≃ ↥(S' : Set W') :=
        { toFun := fun x =>
            ⟨⟨x.1, by
              intro h
              apply hlS
              rw [← h]
              exact x.2⟩, by
              simp [S', x.2]⟩
          invFun := fun y =>
            ⟨y.1.1, by
              have hy := y.2
              simpa [S'] using hy⟩
          left_inv := by
            intro x
            rfl
          right_inv := by
            intro y
            rfl }
      have hcol : ∀ u : ↥(S : Set W), colH (e u).1.1 = colH u.1 := by
        intro u
        rfl
      let iso : (H.induce (S : Set W)) ≃g (H'.induce (S' : Set W')) :=
        { toEquiv := e
          map_rel_iff' := by
            intro u v
            simp [H', e] }
      have hS' : (H'.induce (S' : Set W')).IsTree := iso.isTree_iff.mp hS
      have hH' : H'.IsTree := by
        change (H.induce ({l}ᶜ : Set W)).IsTree
        refine ⟨?_, ?_⟩
        · exact hH.connected.induce_compl_singleton_of_degree_eq_one hdl
        · exact hH.isAcyclic.induce ({l}ᶜ : Set W)
      have hcolH' : ∀ {u v : W'}, H'.Adj u v → colH' u ≠ colH' v := by
        intro u v huv
        exact hcolH (show H.Adj u.1 v.1 from huv)
      let g' : ↥(S' : Set W') → V := fun y => g (e.symm y)
      have hcard_W' : Fintype.card W' = Fintype.card W - 1 := by
        change Fintype.card ↥({l}ᶜ : Set W) = Fintype.card W - 1
        have hsingle : Fintype.card ↥({l} : Set W) = 1 := by
          simpa using Fintype.card_subtype_eq (α := W) l
        rw [Fintype.card_compl_set (s := ({l} : Set W)), hsingle]
      have hcard_lt : Fintype.card W' < n := by
        rw [← hcardW]
        rw [hcard_W']
        have hposW : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨l⟩
        omega
      have hrec := ih (Fintype.card W') hcard_lt W' H' hH' colH' hcolH' B hpos
        S' hS' g' rfl
      have hsplit : (∑ f : W → V,
            if (fun x : ↥(S : Set W) => f x.1) = g then
              treeHomMass H colH B f else 0) =
          ∑ hb : (W' → V) × V,
            if (fun y : ↥(S' : Set W') => hb.1 y.1) = g' then
              treeHomMass H colH B (extendLeafFun l hb.1 hb.2) else 0 := by
        refine Fintype.sum_equiv (leafSplitEquiv (V := V) l) _ _ ?_
        intro f
        have hcond : ((fun x : ↥(S : Set W) => f x.1) = g) ↔
            ((fun y : ↥(S' : Set W') => f (y.1.1)) = g') := by
          constructor
          · intro hfg
            funext y
            have hyS : y.1.1 ∈ S := by
              have hy := y.2
              simpa [S'] using hy
            have hval := congrFun hfg ⟨y.1.1, hyS⟩
            have heq : (⟨y.1.1, hyS⟩ : ↥(S : Set W)) = e.symm y := by
              apply Subtype.ext
              rfl
            rw [hval, heq]
          · intro hfg
            funext x
            have := congrFun hfg (e x)
            simpa [g', e] using this
        by_cases hc : (fun x : ↥(S : Set W) => f x.1) = g
        · have hc' : (fun y : ↥(S' : Set W') =>
              ((leafSplitEquiv (V := V) l f).1) y.1) = g' := by
            simpa [leafSplitEquiv_apply'] using hcond.mp hc
          rw [if_pos hc, if_pos hc', leafSplitEquiv_apply', extendLeafFun_extend]
        · have hc' : ¬ (fun y : ↥(S' : Set W') =>
              ((leafSplitEquiv (V := V) l f).1) y.1) = g' := by
            intro hb
            apply hc
            apply hcond.mpr
            simpa [leafSplitEquiv_apply'] using hb
          rw [if_neg hc, if_neg hc']
      rw [hsplit, Fintype.sum_prod_type]
      have hinner : ∀ h : W' → V,
          (∑ b : V, if (fun y : ↥(S' : Set W') => h y.1) = g' then
              treeHomMass H colH B (extendLeafFun l h b) else 0) =
            if (fun y : ↥(S' : Set W') => h y.1) = g' then
              treeHomMass H' colH' B h else 0 := by
        intro h
        by_cases hh : (fun y : ↥(S' : Set W') => h y.1) = g'
        · have hleft : (∑ b : V, if (fun y : ↥(S' : Set W') => h y.1) = g' then
              treeHomMass H colH B (extendLeafFun l h b) else 0) =
              ∑ b : V, treeHomMass H colH B (extendLeafFun l h b) := by
            exact Finset.sum_congr rfl fun b _ => if_pos hh
          have hright : (if (fun y : ↥(S' : Set W') => h y.1) = g' then
              treeHomMass H' colH' B h else 0) = treeHomMass H' colH' B h := if_pos hh
          rw [hleft, hright]
          simpa [H', colH'] using
            sum_treeHomMass_extendLeaf H colH hcolH B hpos hp_adj hp_unique hdeg_l h
        · rw [if_neg hh]
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg hh]
      rw [Finset.sum_congr rfl (fun h _ => hinner h)]
      rw [hrec]
      have he : ∀ u v : ↥(S : Set W),
          (H'.induce (S' : Set W')).Adj (e u) (e v) ↔
            (H.induce (S : Set W)).Adj u v := by
        intro u v
        simp [H', e]
      exact (treeHomMass_iso e (H.induce (S : Set W))
        (H'.induce (S' : Set W')) he
        (fun x : ↥(S : Set W) => colH x.1)
        (fun x : ↥(S' : Set W') => colH x.1.1)
        hcol B g).symm

/-- Two finite probability distributions are equal as soon as their mass
functions agree. -/
lemma FinProb.ext_mass {α : Type*} [Fintype α] {p q : FinProb α}
    (h : p.mass = q.mass) : p = q := by
  cases p
  cases q
  simp only [FinProb.mk.injEq]
  exact h

/-- Restriction of a random tree homomorphism to a connected induced subtree
is again a random tree homomorphism. -/
theorem treeHomLaw_map_induce
    {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (S : Finset W) (hS : (H.induce (S : Set W)).IsTree) :
    (treeHomLaw H hH colH hcolH B hpos hE).map
        (fun f : W → V => fun x : ↥(S : Set W) => f x.1) =
      treeHomLaw (H.induce (S : Set W)) hS
        (fun x : ↥(S : Set W) => colH x.1)
        (by intro x y hxy; exact hcolH hxy) B hpos hE := by
  classical
  apply FinProb.ext_mass
  funext g
  rw [FinProb.map_apply]
  change (∑ f : W → V,
      if (fun x : ↥(S : Set W) => f x.1) = g then
        treeHomMass H colH B f / (ecard B.G : ℝ) else 0) =
      treeHomMass (H.induce (S : Set W))
        (fun x : ↥(S : Set W) => colH x.1) B g / (ecard B.G : ℝ)
  have hfactor : ∀ f : W → V,
      (if (fun x : ↥(S : Set W) => f x.1) = g then
          treeHomMass H colH B f / (ecard B.G : ℝ) else 0) =
      (if (fun x : ↥(S : Set W) => f x.1) = g then
          treeHomMass H colH B f else 0) / (ecard B.G : ℝ) := by
    intro f
    by_cases h : (fun x : ↥(S : Set W) => f x.1) = g
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp
  rw [Finset.sum_congr rfl (fun f _ => hfactor f)]
  rw [← Finset.sum_div]
  rw [sum_restrict_treeHomMass V (Fintype.card W) W H hH colH hcolH B hpos S hS g rfl]

end LeafCondition
