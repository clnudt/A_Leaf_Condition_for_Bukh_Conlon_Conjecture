import LeafCondition.Host
import LeafCondition.Prob
import Mathlib

/-!
# The random tree-homomorphism law

This file formalises Lemma 2.4 of the paper.  A class-preserving homomorphism
from a bipartite tree `H` into a bipartite host gets the weight
`e(G)⁻¹ ∏_v d_G(φ(v))^{1 - d_H(v)}`.  The main result of this file is that the
weights sum to one, i.e. the partition identity for tree homomorphisms.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- A class-preserving homomorphism from a tree into a bipartite host. -/
def IsClassHom (H : SimpleGraph W) (colH : W → Bool) (B : BipartiteHost V)
    (f : W → V) : Prop :=
  (∀ w : W, B.colour (f w) = colH w) ∧
    ∀ {u v : W}, H.Adj u v → B.G.Adj (f u) (f v)

/-- The unnormalised weight of a map `f : W → V` on a tree `H`. -/
noncomputable def rawWeight (H : SimpleGraph W) (B : BipartiteHost V) (f : W → V) : ℝ :=
  ∏ w : W, (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ))

/-- Weight including the support condition. -/
noncomputable def treeHomMass (H : SimpleGraph W) (colH : W → Bool) (B : BipartiteHost V)
    (f : W → V) : ℝ := by
  classical
  exact if IsClassHom H colH B f then rawWeight H B f else 0

/-- Sum over class-preserving homomorphisms sending the root `r` to `a`. -/
noncomputable def rootSum (H : SimpleGraph W) (colH : W → Bool) (B : BipartiteHost V)
    (r : W) (a : V) : ℝ := by
  classical
  exact ∑ f : W → V, if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0

lemma deg_eq_degree (G : SimpleGraph W) (v : W) : deg G v = G.degree v := by
  classical
  rw [deg, nbrs_card_eq_degree]

lemma deg_eq_degree_inst (G : SimpleGraph W) (v : W)
    (inst : Fintype (G.neighborSet v)) :
    deg G v = @SimpleGraph.degree W G v inst := by
  classical
  rw [deg, nbrs_card_eq_degree]
  congr 1
  exact Subsingleton.elim _ _

/-- Vertices of the complement of `{l}` are different from `l`. -/
lemma leafVertex_ne {l : W} (w : ↥({l}ᶜ : Set W)) : w.1 ≠ l := by
  intro h
  exact w.2 (by simpa [h])

/-- Extend a map on the vertices different from `l` by sending `l` to `b`. -/
def extendLeafFun (l : W) (g : ↥({l}ᶜ : Set W) → V) (b : V) : W → V :=
  fun w => if h : w = l then b else g ⟨w, by simpa using h⟩

/-- Splitting a map `W → V` into its values away from `l` and at `l`. -/
def leafSplitEquiv (l : W) : (W → V) ≃ (↥({l}ᶜ : Set W) → V) × V where
  toFun f := (fun w => f w.1, f l)
  invFun gb := extendLeafFun l gb.1 gb.2
  left_inv f := by
    funext w
    by_cases h : w = l
    · subst h; simp [extendLeafFun]
    · simp [extendLeafFun, h]
  right_inv gb := by
    rcases gb with ⟨g, b⟩
    refine Prod.ext ?_ ?_
    · funext w
      simp [extendLeafFun, leafVertex_ne w]
    · simp [extendLeafFun]

@[simp] lemma leafSplitEquiv_symm_apply (l : W) (g : ↥({l}ᶜ : Set W) → V) (b : V) :
    (leafSplitEquiv (V := V) l).symm (g, b) = extendLeafFun l g b := rfl

@[simp] lemma extendLeafFun_extend (l : W) (f : W → V) :
    extendLeafFun l (fun w : ↥({l}ᶜ : Set W) => f w.1) (f l) = f := by
  funext w
  by_cases h : w = l
  · subst h; simp [extendLeafFun]
  · simp [extendLeafFun, h]

/-- Summing a constant over the neighbours of `x`. -/
lemma sum_ite_adj (B : BipartiteHost V) (x : V) (c : ℝ) :
    (∑ b : V, if B.G.Adj b x then c else 0) = (deg B.G x : ℝ) * c := by
  classical
  have hset : (Finset.univ.filter (fun b : V => B.G.Adj b x)) = nbrs B.G x := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrs]
    exact SimpleGraph.adj_comm B.G b x
  calc
    (∑ b : V, if B.G.Adj b x then c else 0)
        = ∑ b ∈ Finset.univ.filter (fun b : V => B.G.Adj b x), c := by
            rw [Finset.sum_filter]
    _ = (Finset.univ.filter (fun b : V => B.G.Adj b x)).card • c :=
            Finset.sum_const c
    _ = (nbrs B.G x).card • c := by rw [hset]
    _ = (deg B.G x : ℝ) * c := by
            rw [deg, nsmul_eq_mul]

/-- The class-preservation condition after adjoining a leaf `l` with unique neighbour `p`. -/
lemma isClassHom_extend_iff
    (H : SimpleGraph W) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) {l p : W} (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (g : ↥({l}ᶜ : Set W) → V) (b : V) :
    IsClassHom H colH B (extendLeafFun l g b) ↔
      IsClassHom (H.induce ({l}ᶜ : Set W))
        (fun w : ↥({l}ᶜ : Set W) => colH w.1) B g ∧
      B.G.Adj b (g ⟨p, by simpa using hp_adj.ne.symm⟩) := by
  constructor
  · intro hf
    constructor
    · constructor
      · intro w
        have h := hf.1 w.1
        simpa [extendLeafFun, leafVertex_ne w] using h
      · intro u v huv
        have h := hf.2 (show H.Adj u.1 v.1 from huv)
        simpa [extendLeafFun, leafVertex_ne u, leafVertex_ne v] using h
    · have h := hf.2 hp_adj
      simpa [extendLeafFun, hp_adj.ne.symm] using h
  · rintro ⟨hg, hb⟩
    constructor
    · intro w
      by_cases hw : w = l
      · rw [hw]
        have hbl : extendLeafFun l g b l = b := by simp [extendLeafFun]
        rw [hbl]
        have hgp : B.colour (g ⟨p, by simpa using hp_adj.ne.symm⟩) = colH p := hg.1 _
        have hbne : B.colour b ≠ B.colour (g ⟨p, by simpa using hp_adj.ne.symm⟩) :=
          B.proper hb
        have hcolne : colH l ≠ colH p := hcolH hp_adj
        cases h1 : B.colour b <;> cases h2 : colH l <;> cases h3 : colH p <;> simp_all
      · have hgcol := hg.1 ⟨w, by simpa using hw⟩
        simpa [extendLeafFun, hw] using hgcol
    · intro u v huv
      by_cases hu : u = l
      · rw [hu] at huv ⊢
        have hv : v = p := hp_unique v huv
        rw [hv]
        simpa [extendLeafFun, hp_adj.ne.symm] using hb
      · by_cases hv : v = l
        · rw [hv] at huv ⊢
          have hu' : u = p := hp_unique u huv.symm
          rw [hu']
          simpa [extendLeafFun, hp_adj.ne.symm] using hb.symm
        · have huv' : (H.induce ({l}ᶜ : Set W)).Adj
              ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩ := huv
          have := hg.2 huv'
          simpa [extendLeafFun, hu, hv] using this

/-- Removing a leaf not adjacent to `w` does not change the degree of `w`. -/
lemma deg_induce_compl_eq_of_ne (H : SimpleGraph W) {l p : W}
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    {w : W} (hw_l : w ≠ l) (hw_p : w ≠ p) :
    deg (H.induce ({l}ᶜ : Set W)) ⟨w, by simpa using hw_l⟩ = deg H w := by
  classical
  rw [deg_eq_degree, deg_eq_degree]
  have hsub : H.neighborSet w ⊆ ({l}ᶜ : Set W) := by
    intro x hx
    have hxl : x ≠ l := by
      intro h
      apply hw_p
      apply hp_unique w
      rw [h] at hx
      exact hx.symm
    simpa using hxl
  exact SimpleGraph.degree_induce_of_neighborSet_subset (G := H) (s := ({l}ᶜ : Set W))
    (v := (⟨w, by simpa using hw_l⟩ : ↥({l}ᶜ : Set W))) hsub

/-- Removing the leaf `l` lowers the degree of its unique neighbour `p` by one. -/
lemma deg_induce_compl_leaf_neighbor (H : SimpleGraph W) {l p : W}
    (hp_adj : H.Adj l p) (hp_unique : ∀ x : W, H.Adj l x → x = p) :
    deg H p = deg (H.induce ({l}ᶜ : Set W)) ⟨p, by simpa using hp_adj.ne.symm⟩ + 1 := by
  classical
  let p' : ↥({l}ᶜ : Set W) := ⟨p, by simpa using hp_adj.ne.symm⟩
  let s : Finset ↥({l}ᶜ : Set W) := nbrs (H.induce ({l}ᶜ : Set W)) p'
  have hlmem : l ∈ nbrs H p := by
    rw [mem_nbrs]
    exact hp_adj.symm
  have himage : s.image (Subtype.val : ↥({l}ᶜ : Set W) → W) = (nbrs H p).erase l := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hpy : H.Adj p y.1 := by
        simpa using (mem_nbrs.mp hy)
      rw [Finset.mem_erase, mem_nbrs]
      exact ⟨leafVertex_ne y, hpy⟩
    · intro hx
      rw [Finset.mem_erase, mem_nbrs] at hx
      obtain ⟨hxl, hpx⟩ := hx
      refine Finset.mem_image.mpr ⟨⟨x, by simpa using hxl⟩, ?_, rfl⟩
      rw [mem_nbrs]
      simpa using hpx
  have hcard : s.card = (nbrs H p).card - 1 := by
    calc
      s.card = (s.image (Subtype.val : ↥({l}ᶜ : Set W) → W)).card :=
        (Finset.card_image_of_injective s Subtype.val_injective).symm
      _ = ((nbrs H p).erase l).card := by rw [himage]
      _ = (nbrs H p).card - 1 := Finset.card_erase_of_mem hlmem
  have hpos : 0 < (nbrs H p).card := Finset.card_pos.mpr ⟨l, hlmem⟩
  change (nbrs H p).card = s.card + 1
  rw [hcard]
  exact (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm

/-- The weight of a map after adjoining a leaf `l` with unique neighbour `p`. -/
lemma rawWeight_leaf_eq (H : SimpleGraph W) (B : BipartiteHost V) {l p : W}
    (hdeg_l : deg H l = 1) (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (f : W → V) (hppos : 0 < deg B.G (f p)) :
    rawWeight H B f =
    rawWeight (H.induce ({l}ᶜ : Set W)) B
        (fun w : ↥({l}ᶜ : Set W) => f w.1) /
      (deg B.G (f p) : ℝ) := by
  classical
  unfold rawWeight
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun w : W => (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ))) l]
  have hdl : ((1 : ℤ) - (deg H l : ℤ)) = 0 := by rw [hdeg_l]; norm_num
  rw [hdl, zpow_zero, one_mul]
  change (∏ w : ↥({l}ᶜ : Set W), (deg B.G (f w.1) : ℝ) ^
      ((1 : ℤ) - (deg H w.1 : ℤ))) =
    (∏ w : ↥({l}ᶜ : Set W), (deg B.G (f w.1) : ℝ) ^
      ((1 : ℤ) - (deg (H.induce ({l}ᶜ : Set W)) w : ℤ))) /
      (deg B.G (f p) : ℝ)
  let p' : ↥({l}ᶜ : Set W) := ⟨p, by simpa using hp_adj.ne.symm⟩
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun w : ↥({l}ᶜ : Set W) => (deg B.G (f w.1) : ℝ) ^
      ((1 : ℤ) - (deg H w.1 : ℤ))) p']
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun w : ↥({l}ᶜ : Set W) => (deg B.G (f w.1) : ℝ) ^
      ((1 : ℤ) - (deg (H.induce ({l}ᶜ : Set W)) w : ℤ))) p']
  have hP :
      (∏ w : {w : ↥({l}ᶜ : Set W) // w ≠ p'},
        (deg B.G (f w.1.1) : ℝ) ^ ((1 : ℤ) - (deg H w.1.1 : ℤ))) =
      (∏ w : {w : ↥({l}ᶜ : Set W) // w ≠ p'},
        (deg B.G (f w.1.1) : ℝ) ^
          ((1 : ℤ) - (deg (H.induce ({l}ᶜ : Set W)) w.1 : ℤ))) := by
    refine Finset.prod_congr rfl fun w _ => ?_
    have hw_l : w.1.1 ≠ l := leafVertex_ne w.1
    have hw_p : w.1.1 ≠ p := by
      intro h
      apply w.2
      apply Subtype.ext
      exact h
    have hd : deg (H.induce ({l}ᶜ : Set W)) w.1 = deg H w.1.1 := by
      simpa using deg_induce_compl_eq_of_ne H hp_unique hw_l hw_p
    rw [← hd]
  rw [hP]
  have hdegp : deg H p = deg (H.induce ({l}ᶜ : Set W)) p' + 1 := by
    simpa [p'] using deg_induce_compl_leaf_neighbor H hp_adj hp_unique
  have hne : (deg B.G (f p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hppos)
  have hfactor : (deg B.G (f p) : ℝ) ^ ((1 : ℤ) - (deg H p : ℤ)) =
      (deg B.G (f p) : ℝ) ^
          ((1 : ℤ) - (deg (H.induce ({l}ᶜ : Set W)) p' : ℤ)) *
        (deg B.G (f p) : ℝ)⁻¹ := by
    have hexp : ((1 : ℤ) - (deg H p : ℤ)) =
        ((1 : ℤ) - (deg (H.induce ({l}ᶜ : Set W)) p' : ℤ)) - 1 := by
      rw [hdegp]
      norm_num
    rw [hexp, zpow_sub_one₀ hne]
  rw [hfactor]
  rw [div_eq_mul_inv]
  ring

/-- Removing a leaf from the tree does not change the rooted sum. -/
lemma rootSum_eq_of_leaf
    (H : SimpleGraph W) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v)
    (B : BipartiteHost V) (hpos : ∀ v : V, 0 < deg B.G v) {l p r : W}
    (hrl : r ≠ l) (hp_adj : H.Adj l p)
    (hp_unique : ∀ x : W, H.Adj l x → x = p)
    (hdeg_l : deg H l = 1) (a : V) :
    rootSum H colH B r a =
      rootSum (H.induce ({l}ᶜ : Set W)) (fun w : ↥({l}ᶜ : Set W) => colH w.1) B
        ⟨r, by simpa using hrl⟩ a := by
  classical
  let H' : SimpleGraph ↥({l}ᶜ : Set W) := H.induce ({l}ᶜ : Set W)
  let colH' : ↥({l}ᶜ : Set W) → Bool := fun w => colH w.1
  let r' : ↥({l}ᶜ : Set W) := ⟨r, by simpa using hrl⟩
  let p' : ↥({l}ᶜ : Set W) := ⟨p, by simpa using hp_adj.ne.symm⟩
  change rootSum H colH B r a = rootSum H' colH' B r' a
  unfold rootSum
  have hsplit : (∑ f : W → V,
        if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0) =
      ∑ gb : (↥({l}ᶜ : Set W) → V) × V,
        (if IsClassHom H colH B (extendLeafFun l gb.1 gb.2) ∧
            extendLeafFun l gb.1 gb.2 r = a
          then rawWeight H B (extendLeafFun l gb.1 gb.2) else 0) := by
    refine Fintype.sum_equiv (leafSplitEquiv (V := V) l) _ _ ?_
    intro f
    simp [leafSplitEquiv]
  rw [hsplit, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hinner : (∑ b : V,
        if IsClassHom H colH B (extendLeafFun l g b) ∧
            extendLeafFun l g b r = a
          then rawWeight H B (extendLeafFun l g b) else 0) =
      if IsClassHom H' colH' B g ∧ g r' = a then rawWeight H' B g else 0 := by
    by_cases hC : IsClassHom H' colH' B g ∧ g r' = a
    · rw [if_pos hC]
      have hC1 : IsClassHom H' colH' B g := hC.1
      have hC2 : g r' = a := hC.2
      have hterm : ∀ b : V,
          (if IsClassHom H colH B (extendLeafFun l g b) ∧
              extendLeafFun l g b r = a
            then rawWeight H B (extendLeafFun l g b) else 0) =
          if B.G.Adj b (g p') then rawWeight H' B g / (deg B.G (g p') : ℝ) else 0 := by
        intro b
        have hcond : (IsClassHom H colH B (extendLeafFun l g b) ∧
            extendLeafFun l g b r = a) ↔ B.G.Adj b (g p') := by
          rw [isClassHom_extend_iff H colH hcolH B hp_adj hp_unique g b]
          constructor
          · rintro ⟨⟨_, hadj⟩, _⟩
            exact hadj
          · intro hadj
            refine ⟨⟨hC1, hadj⟩, ?_⟩
            have hre : extendLeafFun l g b r = g r' := by
              simp only [extendLeafFun]
              rw [dif_neg hrl]
            rw [hre, hC2]
        have hgp : extendLeafFun l g b p = g p' := by
          simp [extendLeafFun, p', hp_adj.ne.symm]
        have hext : (fun w : ↥({l}ᶜ : Set W) => extendLeafFun l g b w.1) = g := by
          funext w
          simp [extendLeafFun, leafVertex_ne w]
        have hppos : 0 < deg B.G (extendLeafFun l g b p) := by
          rw [hgp]
          exact hpos (g p')
        have hw := rawWeight_leaf_eq H B hdeg_l hp_adj hp_unique
          (extendLeafFun l g b) hppos
        rw [hw, hext, hgp]
        by_cases hadj : B.G.Adj b (g p')
        · have hc := hcond.mpr hadj
          rw [if_pos hc, if_pos hadj]
        · have hc : ¬ (IsClassHom H colH B (extendLeafFun l g b) ∧
              extendLeafFun l g b r = a) := by
            intro hh
            exact hadj (hcond.mp hh)
          rw [if_neg hc, if_neg hadj]
      rw [Finset.sum_congr rfl (fun b _ => hterm b)]
      rw [sum_ite_adj B (g p') (rawWeight H' B g / (deg B.G (g p') : ℝ))]
      have hne : (deg B.G (g p') : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hpos (g p')))
      field_simp [hne]
    · rw [if_neg hC]
      apply Finset.sum_eq_zero
      intro b _
      have hnot : ¬ (IsClassHom H colH B (extendLeafFun l g b) ∧
          extendLeafFun l g b r = a) := by
        rintro ⟨hHom, hroot⟩
        have hiff := (isClassHom_extend_iff H colH hcolH B hp_adj hp_unique g b).mp hHom
        have hgr : g r' = a := by
          have hre : extendLeafFun l g b r = g r' := by
            simp only [extendLeafFun]
            rw [dif_neg hrl]
          rw [← hre]
          exact hroot
        exact hC ⟨hiff.1, hgr⟩
      rw [if_neg hnot]
  exact hinner

/-- The rooted partition identity: fixing the image of a root `r` at a vertex `a`
of the correct colour gives total mass `deg a`. -/
theorem rootSum_eq_of_card (V : Type*) [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (W : Type*) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W), H.IsTree →
      ∀ (colH : W → Bool),
        (∀ {u v : W}, H.Adj u v → colH u ≠ colH v) →
      ∀ (B : BipartiteHost V),
        (∀ v : V, 0 < deg B.G v) →
      ∀ (r : W) (a : V), Fintype.card W = n → B.colour a = colH r →
      rootSum H colH B r a = (deg B.G a : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H hH colH hcolH B hpos r a hcardW hcolr
    by_cases hcard1 : Fintype.card W = 1
    · haveI : Subsingleton W :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hdegzero : ∀ w : W, deg H w = 0 := by
        intro w
        rw [deg]
        rw [Finset.card_eq_zero]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxadj : H.Adj w x := mem_nbrs.mp hx
        have hwx : w = x := Subsingleton.elim w x
        rw [hwx] at hxadj
        exact H.loopless.irrefl (a := x) hxadj
      have hraw : ∀ f : W → V, rawWeight H B f = (deg B.G (f r) : ℝ) := by
        intro f
        unfold rawWeight
        calc
          (∏ w : W, (deg B.G (f w) : ℝ) ^ ((1 : ℤ) - (deg H w : ℤ)))
              = ∏ _w : W, (deg B.G (f r) : ℝ) := by
                refine Finset.prod_congr rfl fun w _ => ?_
                have hw : w = r := Subsingleton.elim w r
                rw [hw, hdegzero r]
                simp
          _ = (deg B.G (f r) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, hcard1, pow_one]
      let f0 : W → V := fun _ => a
      have hf0 : IsClassHom H colH B f0 ∧ f0 r = a := by
        constructor
        · constructor
          · intro w
            have hw : w = r := Subsingleton.elim w r
            rw [hw]
            exact hcolr
          · intro u v huv
            have huv' : u = v := Subsingleton.elim u v
            subst huv'
            exfalso
            exact H.loopless.irrefl (a := _) huv
        · rfl
      have hsum : (∑ f : W → V,
            (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0)) =
          rawWeight H B f0 := by
        have hsingle : (∑ f : W → V,
            (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0)) =
            (if IsClassHom H colH B f0 ∧ f0 r = a then rawWeight H B f0 else 0) := by
          apply Finset.sum_eq_single f0
          · intro f _ hfne
            have hnot : ¬ (IsClassHom H colH B f ∧ f r = a) := by
              rintro ⟨_, hfr⟩
              apply hfne
              funext w
              have hw : w = r := Subsingleton.elim w r
              rw [hw]
              exact hfr
            simp [hnot]
          · intro hnot
            simp at hnot
        rw [hsingle, if_pos hf0]
      unfold rootSum
      rw [hsum, hraw f0]
    · have hcard_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      have hcard_gt1 : 1 < Fintype.card W := by omega
      haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hcard_gt1
      letI hLoc : H.LocallyFinite := fun v => by
        classical
        infer_instance
      haveI : Finite H.edgeSet := by
        classical
        infer_instance
      obtain ⟨u, v, huv, hdu, hdv⟩ := hH.exists_ne_and_degree_eq_one
      have hleaf : ∃ l : W, l ≠ r ∧ H.degree l = 1 := by
        by_cases hur : u = r
        · refine ⟨v, ?_, hdv⟩
          intro hvr
          exact huv (hur.trans hvr.symm)
        · exact ⟨u, hur, hdu⟩
      obtain ⟨l, hlr, hdl⟩ := hleaf
      have hdeg_l : deg H l = 1 := by
        rw [deg_eq_degree_inst H l (hLoc l)]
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
      have hcard_W' : Fintype.card ↥({l}ᶜ : Set W) = Fintype.card W - 1 := by
        have hsingle : Fintype.card ↥({l} : Set W) = 1 := by
          simpa using Fintype.card_subtype_eq (α := W) l
        rw [Fintype.card_compl_set (s := ({l} : Set W)), hsingle]
      have hcard_W'_lt : Fintype.card ↥({l}ᶜ : Set W) < n := by
        rw [← hcardW]
        rw [hcard_W']
        omega
      have hH' : (H.induce ({l}ᶜ : Set W)).IsTree := by
        refine ⟨?_, ?_⟩
        · exact hH.connected.induce_compl_singleton_of_degree_eq_one hdl
        · exact hH.isAcyclic.induce ({l}ᶜ : Set W)
      let colH' : ↥({l}ᶜ : Set W) → Bool := fun w => colH w.1
      have hcolH' : ∀ {u v : ↥({l}ᶜ : Set W)},
          (H.induce ({l}ᶜ : Set W)).Adj u v → colH' u ≠ colH' v := by
        intro u v huv
        exact hcolH (show H.Adj u.1 v.1 from huv)
      let r' : ↥({l}ᶜ : Set W) := ⟨r, by simpa using hlr.symm⟩
      have hcolr' : B.colour a = colH' r' := by
        simpa [colH', r'] using hcolr
      have hrec := ih (Fintype.card ↥({l}ᶜ : Set W)) hcard_W'_lt
        ↥({l}ᶜ : Set W)
        (H.induce ({l}ᶜ : Set W)) hH' colH' hcolH' B hpos r' a rfl hcolr'
      have hstep := rootSum_eq_of_leaf H colH hcolH B hpos hlr.symm hp_adj hp_unique
        hdeg_l a
      rw [hstep]
      simpa [colH', r'] using hrec

/-- The partition identity for tree homomorphisms. -/
theorem sum_treeHomMass (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v) (B : BipartiteHost V)
    (hpos : ∀ v : V, 0 < deg B.G v) :
    (∑ f : W → V, treeHomMass H colH B f) = (ecard B.G : ℝ) := by
  classical
  obtain ⟨r⟩ := hH.connected.nonempty
  have hpoint : ∀ f : W → V,
      treeHomMass H colH B f =
        ∑ a : V,
          (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0) := by
    intro f
    by_cases hf : IsClassHom H colH B f
    · have hmass : treeHomMass H colH B f = rawWeight H B f := by
        simp [treeHomMass, hf]
      have hsum : (∑ a : V,
            (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0)) =
          rawWeight H B f := by
        have hsingle : (∑ a : V,
              (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0)) =
            (if IsClassHom H colH B f ∧ f r = f r then rawWeight H B f else 0) := by
          apply Finset.sum_eq_single (f r)
          · intro a _ ha
            have hne : f r ≠ a := fun h => ha h.symm
            simp [hf, hne]
          · intro hnot
            simp at hnot
        rw [hsingle]
        simp [hf]
      rw [hmass]
      exact hsum.symm
    · have hmass : treeHomMass H colH B f = 0 := by
        simp [treeHomMass, hf]
      have hsum : (∑ a : V,
            (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp [hf]
      rw [hmass, hsum]
  have hswap : (∑ f : W → V, treeHomMass H colH B f) =
      ∑ a : V, rootSum H colH B r a := by
    calc
      (∑ f : W → V, treeHomMass H colH B f)
          = ∑ f : W → V, ∑ a : V,
              (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0) := by
            refine Finset.sum_congr rfl fun f _ => hpoint f
      _ = ∑ a : V, ∑ f : W → V,
              (if IsClassHom H colH B f ∧ f r = a then rawWeight H B f else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ a : V, rootSum H colH B r a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rfl
  have hcongr : ∀ a : V, rootSum H colH B r a =
      if B.colour a = colH r then (deg B.G a : ℝ) else 0 := by
    intro a
    by_cases ha : B.colour a = colH r
    · rw [if_pos ha]
      exact rootSum_eq_of_card V (Fintype.card W) W H hH colH hcolH B hpos r a rfl ha
    · rw [if_neg ha]
      have hzero : rootSum H colH B r a = 0 := by
        unfold rootSum
        apply Finset.sum_eq_zero
        intro f _
        have hnot : ¬ (IsClassHom H colH B f ∧ f r = a) := by
          rintro ⟨hf, hfa⟩
          apply ha
          have hcol : B.colour (f r) = colH r := hf.1 r
          rwa [hfa] at hcol
        simp [hnot]
      exact hzero
  calc
    (∑ f : W → V, treeHomMass H colH B f)
        = ∑ a : V, rootSum H colH B r a := hswap
    _ = ∑ a : V, (if B.colour a = colH r then (deg B.G a : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => hcongr a
    _ = ∑ a ∈ Finset.univ.filter (fun a => B.colour a = colH r), (deg B.G a : ℝ) := by
          rw [Finset.sum_filter]
    _ = (ecard B.G : ℝ) := by
          have hclass := B.sum_deg_class (colH r)
          exact_mod_cast hclass

/-- The law of a random tree homomorphism. -/
noncomputable def treeHomLaw (H : SimpleGraph W) (hH : H.IsTree) (colH : W → Bool)
    (hcolH : ∀ {u v : W}, H.Adj u v → colH u ≠ colH v) (B : BipartiteHost V)
    (hpos : ∀ v : V, 0 < deg B.G v) (hE : 0 < ecard B.G) : FinProb (W → V) where
  mass f := treeHomMass H colH B f / (ecard B.G : ℝ)
  nonneg f := by
    classical
    unfold treeHomMass
    split_ifs
    · refine div_nonneg (Finset.prod_nonneg fun w _ => ?_) (Nat.cast_nonneg _)
      have hx : (0 : ℝ) < (deg B.G (f w) : ℝ) := by
        exact_mod_cast hpos (f w)
      exact (zpow_pos hx _).le
    · exact div_nonneg le_rfl (Nat.cast_nonneg _)
  sum_eq_one := by
    rw [← Finset.sum_div, sum_treeHomMass H hH colH hcolH B hpos]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hE))

end LeafCondition
