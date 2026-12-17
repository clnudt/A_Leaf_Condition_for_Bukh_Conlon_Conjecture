import LeafCondition.PhaseInitial
import LeafCondition.PhaseClassHomSupport
import LeafCondition.InitialPrediction
import Mathlib

/-!
# The initial phase law and the full tree-homomorphism law

At `D = I` the pending set is the whole inner tree.  This file starts the
identification of the initial phase law with the tree-homomorphism law on the
full tree.  The first ingredients are the vertex partition `V ≃ I ⊕ R` and
the degree decomposition `deg_T v = deg_{T[I]} v + d_R v`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def vertexEquiv : V ≃ ↥rt.I ⊕ ↥rt.R where
  toFun v := by
    classical
    exact if hv : v ∈ rt.I then Sum.inl ⟨v, hv⟩
      else Sum.inr ⟨v, by
        by_contra hvR
        exact hv (by rw [rt.mem_I]; exact hvR)⟩
  invFun s := match s with
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  left_inv v := by
    by_cases hv : v ∈ rt.I
    · simp [hv]
    · have hvR : v ∈ rt.R := by
        by_contra h
        exact hv (by rw [rt.mem_I]; exact h)
      simp [hv]
  right_inv s := by
    rcases s with x | x
    · have hx : x.1 ∈ rt.I := x.2
      simp [hx]
    · have hx : x.1 ∉ rt.I := by
        rw [rt.mem_I]
        simpa using x.2
      simp [hx]

lemma deg_eq_inner_add_dR (v : V) (hv : v ∈ rt.I) :
    LeafCondition.deg rt.G v =
      LeafCondition.deg (rt.innerGraph) ⟨v, hv⟩ + rt.dR v := by
  classical
  have hdisj : Disjoint rt.I rt.R := by
    rw [Finset.disjoint_left]
    intro x hxI hxR
    exact (Finset.mem_sdiff.mp hxI).2 hxR
  have hunion : rt.I ∪ rt.R = Finset.univ := by
    ext x
    by_cases hx : x ∈ rt.R
    · have hxI : x ∉ rt.I := by
        rw [rt.mem_I]
        exact fun h => h hx
      simp [hxI, hx]
    · have hxI : x ∈ rt.I := (rt.mem_I).mpr hx
      simp [hxI, hx]
  have hIn_union : LeafCondition.nbrsIn rt.G v (rt.I ∪ rt.R) =
      LeafCondition.nbrsIn rt.G v rt.I ∪ LeafCondition.nbrsIn rt.G v rt.R := by
    ext u
    simp only [Finset.mem_union, LeafCondition.nbrsIn, Finset.mem_inter]
    tauto
  have hnbrs : LeafCondition.nbrs rt.G v =
      LeafCondition.nbrsIn rt.G v rt.I ∪ LeafCondition.nbrsIn rt.G v rt.R := by
    rw [← hIn_union, hunion]
    change LeafCondition.nbrs rt.G v =
      LeafCondition.nbrs rt.G v ∩ (Finset.univ : Finset V)
    rw [Finset.inter_univ]
  have hcard := LeafCondition.card_nbrsIn_union rt.G v hdisj
  change (LeafCondition.nbrs rt.G v).card =
    (LeafCondition.nbrs (rt.innerGraph) ⟨v, hv⟩).card +
      (LeafCondition.nbrsIn rt.G v rt.R).card
  rw [hnbrs, ← hIn_union, hcard]
  congr 1
  have hdeg := LeafCondition.deg_induce_eq_nbrsIn rt.G rt.I (rt.I : Set V)
    (by intro x; simp) v hv
  simpa [LeafRootedTree.innerGraph, LeafCondition.deg] using hdeg.symm

lemma blockEquiv_inr_apply (D : Finset V) (r : ↥(rt.Rset D))
    (w : ↥rt.R → U) (z : ↥(rt.rootBlockIndex D (Sum.inr r))) :
    (LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) w (Sum.inr r) z =
      w ⟨r.1, rt.Rset_subset_R D r.2⟩ := by
  rw [LeafCondition.blockEquiv_apply]
  have hz : z.1 = ⟨r.1, rt.Rset_subset_R D r.2⟩ :=
    (rt.mem_rootBlockIndex_inr D r z.1).mp z.2
  change w z.1 = w ⟨r.1, rt.Rset_subset_R D r.2⟩
  rw [hz]

lemma map_const_mass {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : FinProb α) (a0 : α)
    (g : β → α) (hg : ∀ b, g b = a0) (hne : Nonempty β) :
    (p.map (fun a (_ : β) => a)).mass g = p.mass a0 := by
  classical
  rw [FinProb.map_apply]
  have h1 : ∀ a : α, (fun _ : β => a) = g ↔ a = a0 := by
    intro a
    constructor
    · intro h
      have hb := congrFun h (Classical.choice hne)
      exact hb.trans (hg (Classical.choice hne))
    · intro h
      funext b
      exact h.trans (hg b).symm
  have hsum : ∀ a : α,
      (if (fun _ : β => a) = g then p.mass a else 0) =
        (if a = a0 then p.mass a else 0) := by
    intro a
    rw [if_congr (h1 a) rfl rfl]
  simp_rw [hsum]
  simp

lemma blockDist_inr_mass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (D : Finset V)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (r : ↥(rt.Rset D)) (w : ↥rt.R → U) :
    (rt.blockDist B hpos D K x (Sum.inr r)).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
          (rt.exists_unique_rootBlock D)) w (Sum.inr r)) =
      (LeafCondition.hostStep B hpos
        (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).mass
        (w ⟨r.1, rt.Rset_subset_R D r.2⟩) := by
  classical
  let z0 : ↥(rt.rootBlockIndex D (Sum.inr r)) :=
    ⟨⟨r.1, rt.Rset_subset_R D r.2⟩, (rt.mem_rootBlockIndex_inr D r _).mpr rfl⟩
  haveI : Nonempty ↥(rt.rootBlockIndex D (Sum.inr r)) := ⟨z0⟩
  change ((LeafCondition.hostStep B hpos
      (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).map
        (fun a (_ : ↥(rt.rootBlockIndex D (Sum.inr r))) => a)).mass
      ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex D)
        (rt.exists_unique_rootBlock D)) w (Sum.inr r)) =
    (LeafCondition.hostStep B hpos
      (x (rt.rootParent ⟨r.1, rt.Rset_subset_R D r.2⟩))).mass
      (w ⟨r.1, rt.Rset_subset_R D r.2⟩)
  exact map_const_mass _ _ _ (fun z => rt.blockEquiv_inr_apply D r w z) inferInstance

lemma rootLaw_I_mass (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (x : ↥rt.I → U) (w : ↥rt.R → U) :
    (rt.rootLaw B hpos rt.I K x).mass w =
      ∏ r : ↥rt.R,
        (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r) := by
  classical
  rw [rt.rootLaw_mass]
  rw [Fintype.prod_sum_type]
  haveI : IsEmpty ↥(rt.components rt.I) :=
    (Finset.isEmpty_coe_sort).mpr rt.components_self
  rw [Fintype.prod_empty, one_mul]
  have hprod : (∏ r : ↥(rt.Rset rt.I),
      (rt.blockDist B hpos rt.I K x (Sum.inr r)).mass
        ((LeafCondition.blockEquiv (U := U) (rt.rootBlockIndex rt.I)
          (rt.exists_unique_rootBlock rt.I)) w (Sum.inr r))) =
      ∏ r : ↥(rt.Rset rt.I),
        (LeafCondition.hostStep B hpos
          (x (rt.rootParent ⟨r.1, rt.Rset_subset_R rt.I r.2⟩))).mass
          (w ⟨r.1, rt.Rset_subset_R rt.I r.2⟩) := by
    refine Finset.prod_congr rfl ?_
    intro r _
    exact rt.blockDist_inr_mass B hpos rt.I K x r w
  let e : ↥(rt.Rset rt.I) ≃ ↥rt.R :=
    { toFun := fun r => ⟨r.1, by rw [← rt.Rset_I_eq]; exact r.2⟩
      invFun := fun r => ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩
      left_inv := by intro r; exact Subtype.ext rfl
      right_inv := by intro r; exact Subtype.ext rfl }
  have hR : (∏ r : ↥(rt.Rset rt.I),
      (LeafCondition.hostStep B hpos
        (x (rt.rootParent ⟨r.1, rt.Rset_subset_R rt.I r.2⟩))).mass
        (w ⟨r.1, rt.Rset_subset_R rt.I r.2⟩)) =
      ∏ r : ↥rt.R,
        (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r) := by
    refine Fintype.prod_equiv e
      (fun r : ↥(rt.Rset rt.I) =>
        (LeafCondition.hostStep B hpos
          (x (rt.rootParent ⟨r.1, rt.Rset_subset_R rt.I r.2⟩))).mass
          (w ⟨r.1, rt.Rset_subset_R rt.I r.2⟩))
      (fun r : ↥rt.R =>
        (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r)) ?_
    intro r
    rfl
  exact hprod.trans hR

lemma zpow_neg_natCast_eq_inv_zpow (a : ℝ) (n : ℕ) :
    a ^ (-(n : ℤ)) = (a ^ (-1 : ℤ)) ^ n := by
  rw [← zpow_natCast (a ^ (-1 : ℤ)) n, ← zpow_mul]
  congr 1
  ring

lemma prod_inner_dR_eq_prod_roots (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v)
    (ω : rt.Sample U) :
    (∏ v : ↥rt.I,
        (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-(rt.dR v.1) : ℤ)) =
      ∏ r : ↥rt.R,
        (LeafCondition.deg B.G (ω.1 (rt.rootParent r)) : ℝ) ^ (-1 : ℤ) := by
  classical
  have hstep : ∀ v : ↥rt.I,
      (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-(rt.dR v.1) : ℤ)
        = ∏ r : ↥rt.R,
            (if rt.G.Adj v.1 r.1 then
              (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-1 : ℤ) else 1) := by
    intro v
    set a : ℝ := (LeafCondition.deg B.G (ω.1 v) : ℝ)
    have hcard : (Finset.univ.filter (fun r : ↥rt.R => rt.G.Adj v.1 r.1)).card =
        rt.dR v.1 := by
      rw [show rt.dR v.1 = (LeafCondition.nbrsIn rt.G v.1 rt.R).card from rfl]
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        rw [LeafCondition.mem_nbrsIn]
        exact ⟨(Finset.mem_filter.mp hr).2, r.2⟩
      · intro r1 _ r2 _ h
        exact Subtype.ext h
      · intro y hy
        rw [LeafCondition.mem_nbrsIn] at hy
        exact ⟨⟨y, hy.2⟩, by simp [hy.1], rfl⟩
    have hzpow : a ^ (-(rt.dR v.1) : ℤ) = (a ^ (-1 : ℤ)) ^ rt.dR v.1 :=
      zpow_neg_natCast_eq_inv_zpow a (rt.dR v.1)
    calc a ^ (-(rt.dR v.1) : ℤ)
        = (a ^ (-1 : ℤ)) ^ rt.dR v.1 := hzpow
      _ = (a ^ (-1 : ℤ)) ^
            (Finset.univ.filter (fun r : ↥rt.R => rt.G.Adj v.1 r.1)).card := by
            rw [hcard]
      _ = ∏ r ∈ Finset.univ.filter (fun r : ↥rt.R => rt.G.Adj v.1 r.1),
            (a ^ (-1 : ℤ)) := by
            rw [Finset.prod_const]
      _ = ∏ r : ↥rt.R,
            (if rt.G.Adj v.1 r.1 then a ^ (-1 : ℤ) else 1) := by
            rw [← Finset.prod_filter]
  calc (∏ v : ↥rt.I, (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-(rt.dR v.1) : ℤ))
      = ∏ v : ↥rt.I, ∏ r : ↥rt.R,
          (if rt.G.Adj v.1 r.1 then
            (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-1 : ℤ) else 1) := by
          refine Finset.prod_congr rfl ?_
          intro v _
          exact hstep v
    _ = ∏ r : ↥rt.R, ∏ v : ↥rt.I,
          (if rt.G.Adj v.1 r.1 then
            (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-1 : ℤ) else 1) := by
          rw [Finset.prod_comm]
    _ = ∏ r : ↥rt.R,
          (LeafCondition.deg B.G (ω.1 (rt.rootParent r)) : ℝ) ^ (-1 : ℤ) := by
          refine Finset.prod_congr rfl ?_
          intro r _
          refine (Finset.prod_eq_single (s := Finset.univ)
            (f := fun v : ↥rt.I =>
              if rt.G.Adj v.1 r.1 then
                (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-1 : ℤ) else 1)
            (rt.rootParent r) ?_ ?_).trans ?_
          · intro v _ hne
            have hnot : ¬ rt.G.Adj v.1 r.1 := by
              intro hadj
              have hadj' : rt.G.Adj r.1 v.1 := hadj.symm
              have hv : v.1 = (rt.rootParent r).1 := rt.eq_rootParent_of_adj hadj'
              exact hne (Subtype.ext hv)
            simp [hnot]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
          · have hadj : rt.G.Adj (rt.rootParent r).1 r.1 :=
              (rt.rootParent_adj r).symm
            simp [hadj]

lemma rawWeight_fullMap_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (ω : rt.Sample U) :
    LeafCondition.rawWeight rt.G B (rt.fullMap ω) =
      LeafCondition.rawWeight (rt.innerGraph) B ω.1 *
        ∏ r : ↥rt.R,
          (LeafCondition.deg B.G (ω.1 (rt.rootParent r)) : ℝ) ^ (-1 : ℤ) := by
  classical
  have hdisj : Disjoint rt.I rt.R := by
    rw [Finset.disjoint_left]
    intro x hxI hxR
    exact (Finset.mem_sdiff.mp hxI).2 hxR
  have hunion : rt.I ∪ rt.R = Finset.univ := by
    ext x
    by_cases hx : x ∈ rt.R
    · have hxI : x ∉ rt.I := by
        rw [rt.mem_I]
        exact fun h => h hx
      simp [hxI, hx]
    · have hxI : x ∈ rt.I := (rt.mem_I).mpr hx
      simp [hxI, hx]
  have hsplit : (∏ v : V,
        (LeafCondition.deg B.G (rt.fullMap ω v) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg rt.G v : ℤ))) =
      (∏ v ∈ rt.I,
        (LeafCondition.deg B.G (rt.fullMap ω v) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg rt.G v : ℤ))) *
      (∏ v ∈ rt.R,
        (LeafCondition.deg B.G (rt.fullMap ω v) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg rt.G v : ℤ))) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hroot : (∏ r : ↥rt.R,
        (LeafCondition.deg B.G (rt.fullMap ω r.1) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg rt.G r.1 : ℤ))) = 1 := by
    apply Finset.prod_eq_one
    intro r _
    have hdeg : LeafCondition.deg rt.G r.1 = 1 := (rt.roots_iff_deg_one r.1).mp r.2
    rw [hdeg]
    norm_num
  have hinner_factor : ∀ v : ↥rt.I,
      (LeafCondition.deg B.G (rt.fullMap ω v.1) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg rt.G v.1 : ℤ)) =
        (LeafCondition.deg B.G (ω.1 v) : ℝ) ^
            ((1 : ℤ) - (LeafCondition.deg (rt.innerGraph) v : ℤ)) *
          (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-(rt.dR v.1) : ℤ) := by
    intro v
    rw [rt.fullMap_inner (u := v) ω]
    have hdegpos : (0 : ℝ) < (LeafCondition.deg B.G (ω.1 v) : ℝ) := by
      exact_mod_cast (hpos (ω.1 v))
    have hne : (LeafCondition.deg B.G (ω.1 v) : ℝ) ≠ 0 := ne_of_gt hdegpos
    have hexp : ((1 : ℤ) - (LeafCondition.deg rt.G v.1 : ℤ)) =
        ((1 : ℤ) - (LeafCondition.deg (rt.innerGraph) v : ℤ)) +
          (-(rt.dR v.1) : ℤ) := by
      rw [rt.deg_eq_inner_add_dR v.1 v.2]
      push_cast
      ring
    rw [hexp, zpow_add₀ hne]
  have hinner : (∏ v : ↥rt.I,
        (LeafCondition.deg B.G (rt.fullMap ω v.1) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg rt.G v.1 : ℤ))) =
      (∏ v : ↥rt.I,
        (LeafCondition.deg B.G (ω.1 v) : ℝ) ^
          ((1 : ℤ) - (LeafCondition.deg (rt.innerGraph) v : ℤ))) *
      (∏ v : ↥rt.I, (LeafCondition.deg B.G (ω.1 v) : ℝ) ^ (-(rt.dR v.1) : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro v _
    exact hinner_factor v
  change (∏ v : V,
      (LeafCondition.deg B.G (rt.fullMap ω v) : ℝ) ^
        ((1 : ℤ) - (LeafCondition.deg rt.G v : ℤ))) =
    (∏ v : ↥rt.I,
      (LeafCondition.deg B.G (ω.1 v) : ℝ) ^
        ((1 : ℤ) - (LeafCondition.deg (rt.innerGraph) v : ℤ))) *
    ∏ r : ↥rt.R,
      (LeafCondition.deg B.G (ω.1 (rt.rootParent r)) : ℝ) ^ (-1 : ℤ)
  rw [hsplit]
  rw [← Finset.prod_coe_sort rt.I (fun v : V =>
    (LeafCondition.deg B.G (rt.fullMap ω v) : ℝ) ^
      ((1 : ℤ) - (LeafCondition.deg rt.G v : ℤ)))]
  rw [← Finset.prod_coe_sort rt.R (fun v : V =>
    (LeafCondition.deg B.G (rt.fullMap ω v) : ℝ) ^
      ((1 : ℤ) - (LeafCondition.deg rt.G v : ℤ)))]
  rw [hroot, mul_one]
  rw [hinner]
  rw [prod_inner_dR_eq_prod_roots rt B hpos ω]

lemma isClassHom_fullMap_iff (B : BipartiteHost U) (ω : rt.Sample U) :
    LeafCondition.IsClassHom rt.G rt.colour B (rt.fullMap ω) ↔
      LeafCondition.IsClassHom (rt.innerGraph)
          (fun z : ↥rt.I => rt.colour z.1) B ω.1 ∧
        ∀ r : ↥rt.R, B.G.Adj (ω.1 (rt.rootParent r)) (ω.2 r) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v
      have h := h.1 v.1
      simpa [rt.fullMap_inner (u := v) ω] using h
    · intro v w hvw
      have h := h.2 hvw
      simpa [rt.fullMap_inner (u := v) ω,
        rt.fullMap_inner (u := w) ω] using h
    · intro r
      have h := h.2 (rt.rootParent_adj r)
      simpa [rt.fullMap_root (r := r) ω,
        rt.fullMap_inner (u := rt.rootParent r) ω] using h.symm
  · rintro ⟨hInner, hRoot⟩
    constructor
    · intro v
      by_cases hvI : v ∈ rt.I
      · have h := hInner.1 ⟨v, hvI⟩
        simpa [rt.fullMap_inner (u := ⟨v, hvI⟩) ω] using h
      · have hvR : v ∈ rt.R := by
          by_contra h
          exact hvI (by rw [rt.mem_I]; exact h)
        let r : ↥rt.R := ⟨v, hvR⟩
        have hBadj := hRoot r
        have hcolp := hInner.1 (rt.rootParent r)
        have hcolr := B.adj_class_other hBadj
        have htree := rt.rootParent_adj r
        have hne := rt.colour_proper htree
        have hcolR : rt.colour r.1 = !rt.colour (rt.rootParent r).1 := by
          cases hr : rt.colour r.1 <;>
            cases hp : rt.colour (rt.rootParent r).1 <;> simp_all
        rw [show rt.fullMap ω v = ω.2 r from rt.fullMap_root (r := r) ω]
        calc B.colour (ω.2 r) = !B.colour (ω.1 (rt.rootParent r)) := hcolr
          _ = !rt.colour (rt.rootParent r).1 := by rw [hcolp]
          _ = rt.colour r.1 := hcolR.symm
    · intro u v huv
      by_cases huI : u ∈ rt.I
      · by_cases hvI : v ∈ rt.I
        · have huv' : (rt.innerGraph).Adj ⟨u, huI⟩ ⟨v, hvI⟩ := huv
          have h := hInner.2 huv'
          simpa [rt.fullMap_inner (u := ⟨u, huI⟩) ω,
            rt.fullMap_inner (u := ⟨v, hvI⟩) ω] using h
        · have hvR : v ∈ rt.R := by
            by_contra h
            exact hvI (by rw [rt.mem_I]; exact h)
          let r : ↥rt.R := ⟨v, hvR⟩
          have hparent : u = (rt.rootParent r).1 :=
            rt.eq_rootParent_of_adj (r := r) (v := u)
              (by simpa using huv.symm)
          have h := hRoot r
          rw [hparent]
          rw [show v = r.1 from rfl]
          simpa [rt.fullMap_root (r := r) ω,
            rt.fullMap_inner (u := rt.rootParent r) ω] using h
      · by_cases hvI : v ∈ rt.I
        · have huR : u ∈ rt.R := by
            by_contra h
            exact huI (by rw [rt.mem_I]; exact h)
          let r : ↥rt.R := ⟨u, huR⟩
          have hparent : v = (rt.rootParent r).1 :=
            rt.eq_rootParent_of_adj (r := r) (v := v) huv
          have h := hRoot r
          rw [hparent]
          rw [show u = r.1 from rfl]
          simpa [rt.fullMap_root (r := r) ω,
            rt.fullMap_inner (u := rt.rootParent r) ω] using h.symm
        · have huR : u ∈ rt.R := by
            by_contra h
            exact huI (by rw [rt.mem_I]; exact h)
          have hvR : v ∈ rt.R := by
            by_contra h
            exact hvI (by rw [rt.mem_I]; exact h)
          exact (rt.R_independent huR hvR huv).elim

lemma innerPhaseLaw_I_mass_eq_treeHomLaw (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (ω : rt.Sample U) :
    (rt.innerPhaseLaw B hpos hE rt.I K).mass ω =
      (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B hpos hE).mass
        (rt.fullMap ω) := by
  classical
  let x : ↥rt.I → U := ω.1
  let w : ↥rt.R → U := ω.2
  change (rt.phaseLaw B hpos rt.I K (rt.innerLaw B hpos hE)).mass (x, w) =
    (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B hpos hE).mass
      (rt.fullMap ω)
  rw [rt.phaseLaw_mass, rt.rootLaw_I_mass B hpos K x w]
  have hInnerLaw_eq : (rt.innerLaw B hpos hE).mass x =
      treeHomMass (rt.innerGraph) (fun z : ↥rt.I => rt.colour z.1) B x /
        (ecard B.G : ℝ) := rfl
  have hTreeLaw_eq :
      (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B hpos hE).mass
        (rt.fullMap ω) =
        treeHomMass rt.G rt.colour B (rt.fullMap ω) / (ecard B.G : ℝ) := rfl
  rw [hInnerLaw_eq, hTreeLaw_eq]
  by_cases hInner : IsClassHom (rt.innerGraph)
      (fun z : ↥rt.I => rt.colour z.1) B x
  · by_cases hRootAdj : ∀ r : ↥rt.R, B.G.Adj (x (rt.rootParent r)) (w r)
    · have hFull : IsClassHom rt.G rt.colour B (rt.fullMap ω) :=
        (rt.isClassHom_fullMap_iff B ω).mpr ⟨hInner, hRootAdj⟩
      have hInnerMass : treeHomMass (rt.innerGraph)
          (fun z : ↥rt.I => rt.colour z.1) B x =
          LeafCondition.rawWeight (rt.innerGraph) B x := by
        unfold treeHomMass
        rw [if_pos hInner]
      have hTreeMass : treeHomMass rt.G rt.colour B (rt.fullMap ω) =
          LeafCondition.rawWeight rt.G B (rt.fullMap ω) := by
        unfold treeHomMass
        rw [if_pos hFull]
      have hhost : (∏ r : ↥rt.R,
          (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r)) =
          ∏ r : ↥rt.R,
            (1 / (LeafCondition.deg B.G (x (rt.rootParent r)) : ℝ)) := by
        refine Finset.prod_congr rfl ?_
        intro r _
        rw [LeafCondition.hostStep_apply, if_pos (hRootAdj r)]
      have hinv : (∏ r : ↥rt.R,
          1 / (LeafCondition.deg B.G (x (rt.rootParent r)) : ℝ)) =
          ∏ r : ↥rt.R,
            (LeafCondition.deg B.G (x (rt.rootParent r)) : ℝ) ^ (-1 : ℤ) := by
        refine Finset.prod_congr rfl ?_
        intro r _
        rw [zpow_neg_one, one_div]
      rw [hInnerMass, hTreeMass, hhost, hinv]
      dsimp only [x, w]
      rw [show LeafCondition.rawWeight (rt.innerGraph) B ω.1 / (ecard B.G : ℝ) *
          (∏ r : ↥rt.R,
            (LeafCondition.deg B.G (ω.1 (rt.rootParent r)) : ℝ) ^ (-1 : ℤ)) =
          (LeafCondition.rawWeight (rt.innerGraph) B ω.1 *
            ∏ r : ↥rt.R,
              (LeafCondition.deg B.G (ω.1 (rt.rootParent r)) : ℝ) ^ (-1 : ℤ)) /
            (ecard B.G : ℝ) by ring]
      rw [← rt.rawWeight_fullMap_eq B hpos ω]
    · push_neg at hRootAdj
      obtain ⟨r, hr⟩ := hRootAdj
      dsimp only [x, w] at hr
      have hprod_zero : (∏ r : ↥rt.R,
          (LeafCondition.hostStep B hpos (x (rt.rootParent r))).mass (w r)) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by
          rw [LeafCondition.hostStep_apply, if_neg hr])
      rw [hprod_zero, mul_zero]
      have hNotFull : ¬ IsClassHom rt.G rt.colour B (rt.fullMap ω) := by
        intro hFull
        exact hr (((rt.isClassHom_fullMap_iff B ω).mp hFull).2 r)
      have hTreeMassZero : treeHomMass rt.G rt.colour B (rt.fullMap ω) = 0 := by
        unfold treeHomMass
        rw [if_neg hNotFull]
      rw [hTreeMassZero, zero_div]
  · have hInnerMassZero : treeHomMass (rt.innerGraph)
        (fun z : ↥rt.I => rt.colour z.1) B x = 0 := by
      unfold treeHomMass
      rw [if_neg hInner]
    rw [hInnerMassZero, zero_div, zero_mul]
    have hNotFull : ¬ IsClassHom rt.G rt.colour B (rt.fullMap ω) := by
      intro hFull
      exact hInner ((rt.isClassHom_fullMap_iff B ω).mp hFull).1
    have hTreeMassZero : treeHomMass rt.G rt.colour B (rt.fullMap ω) = 0 := by
      unfold treeHomMass
      rw [if_neg hNotFull]
    rw [hTreeMassZero, zero_div]

noncomputable def sampleEquiv : rt.Sample U ≃ (V → U) where
  toFun := rt.fullMap
  invFun f :=
    (fun v : ↥rt.I => f v.1, fun r : ↥rt.R => f r.1)
  left_inv ω := by
    apply Prod.ext
    · funext v
      exact rt.fullMap_inner (u := v) ω
    · funext r
      exact rt.fullMap_root (r := r) ω
  right_inv f := by
    funext v
    by_cases hv : v ∈ rt.I
    · have h := rt.fullMap_inner (u := ⟨v, hv⟩)
        (ω := (fun v : ↥rt.I => f v.1, fun r : ↥rt.R => f r.1))
      simpa using h
    · have hvR : v ∈ rt.R := by
        by_contra h
        exact hv (by rw [rt.mem_I]; exact h)
      have h := rt.fullMap_root (r := ⟨v, hvR⟩)
        (ω := (fun v : ↥rt.I => f v.1, fun r : ↥rt.R => f r.1))
      simpa using h

lemma innerPhaseLaw_I_eq_treeHomLaw_map (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J) :
    (rt.innerPhaseLaw B hpos hE rt.I K).map rt.sampleEquiv =
      treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B hpos hE := by
  classical
  apply FinProb.ext_mass
  funext f
  rw [FinProb.map_apply]
  rw [Finset.sum_eq_single (rt.sampleEquiv.symm f)]
  · simp only [rt.sampleEquiv.apply_symm_apply, if_true]
    rw [rt.innerPhaseLaw_I_mass_eq_treeHomLaw B hpos hE K
      (rt.sampleEquiv.symm f)]
    congr 1
    exact rt.sampleEquiv.apply_symm_apply f
  · intro ω _ hne
    have hiff : rt.sampleEquiv ω ≠ f := by
      intro h
      apply hne
      apply rt.sampleEquiv.injective
      rw [h, rt.sampleEquiv.apply_symm_apply f]
    simp [hiff]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

noncomputable def initialPredictionEvent
    (g : (↥rt.R → U) → (↥rt.I → U)) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω => ω.1 = g ω.2)

lemma mem_initialPredictionEvent
    {g : (↥rt.R → U) → (↥rt.I → U)} {ω : rt.Sample U} :
    ω ∈ rt.initialPredictionEvent g ↔ ω.1 = g ω.2 := by
  have hdef : rt.initialPredictionEvent g =
      (Finset.univ : Finset (rt.Sample U)).filter (fun ω => ω.1 = g ω.2) := rfl
  rw [hdef, Finset.mem_filter]
  simp

lemma sampleEquiv_mem_predictionEvent
    (g : (↥rt.R → U) → (↥rt.I → U)) (ω : rt.Sample U) :
    rt.sampleEquiv ω ∈ predictionEvent rt g ↔
      ω ∈ rt.initialPredictionEvent g := by
  rw [mem_predictionEvent, rt.mem_initialPredictionEvent]
  have h1 : (fun i : ↥rt.I => (rt.sampleEquiv ω) i.1) = ω.1 := by
    funext i
    exact rt.fullMap_inner (u := i) ω
  have h2 : (fun r : ↥rt.R => (rt.sampleEquiv ω) r.1) = ω.2 := by
    funext r
    exact rt.fullMap_root (r := r) ω
  rw [h1, h2]

lemma treeHomLaw_prob_predictionEvent_eq (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (g : (↥rt.R → U) → (↥rt.I → U)) :
    (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B hpos hE).prob
        (predictionEvent rt g) =
      (rt.innerPhaseLaw B hpos hE rt.I K).prob
        (rt.initialPredictionEvent g) := by
  classical
  rw [← rt.innerPhaseLaw_I_eq_treeHomLaw_map B hpos hE K]
  rw [FinProb.prob_map]
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact rt.sampleEquiv_mem_predictionEvent g ω

lemma innerPhaseLaw_predictionEvent_le (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < LeafCondition.deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (hcard : 2 ≤ Fintype.card V)
    (g : (↥rt.R → U) → (↥rt.I → U)) :
    (rt.innerPhaseLaw B hpos hE rt.I K).prob
        (rt.initialPredictionEvent g) ≤
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) := by
  rw [← rt.treeHomLaw_prob_predictionEvent_eq B hpos hE K g]
  exact prob_predictionEvent_le rt B hNr hn hκ1 hcard g

end LeafRootedTree

end LeafCondition
