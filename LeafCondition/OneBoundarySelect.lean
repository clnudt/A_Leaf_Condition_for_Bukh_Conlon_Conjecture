import LeafCondition.OneBoundaryCopy

/-!
# Sequential packing of `U`-interior embeddings

Given `k` selected group copies whose pairs `(f, b_i)` are good, we choose the
`U`-interior embeddings one by one, avoiding the fixed root and `V`-interior
images and the previously chosen interiors.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- A uniform bound on the size of the forbidden set in the sequential
packing. -/
noncomputable def oneBoundaryForbiddenBound {Uset : Finset V} {k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam) : ℕ :=
  Fintype.card (rt.oneBoundarySmallTree hbound hadm).Root +
    k * Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner +
    k * Fintype.card ↥Uset

/-- The partial-choice property for the first `n` selected group copies. -/
def PrefixChoice {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W)
    (f : ↥(rt.Rset Uset) → W)
    (sel : Fin k → Fin K)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (n : ℕ) (hn : n ≤ k) (xU : Fin n → (↥Uset → W)) : Prop :=
  (∀ j : Fin n, rt.IsLocalEmbedding B (xU j) f
      (rt.boundaryRecord Uset yI
        (φ (Sum.inr (sel (Fin.castLE hn j),
          rt.oneBoundaryInner hbound hadm))) z0)) ∧
  (∀ j : Fin n, Function.Injective (xU j)) ∧
  (∀ j : Fin n, Disjoint (oneBoundaryUimg (xU j)) (rt.oneBoundaryFroot f)) ∧
  (∀ j : Fin n, Disjoint (oneBoundaryUimg (xU j))
      (rt.oneBoundaryVroot hbound hadm φ)) ∧
  (∀ j : Fin n, ∀ l : Fin k, Disjoint (oneBoundaryUimg (xU j))
      (rt.oneBoundaryVimg hbound hadm sel φ l)) ∧
  (∀ j : Fin n, ∀ l : Fin n, j ≠ l →
      Disjoint (oneBoundaryUimg (xU j)) (oneBoundaryUimg (xU l)))

set_option maxHeartbeats 1000000 in
/-- Sequential packing: choose the `U`-interior embeddings one by one. -/
lemma exists_prefixChoice {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (sel : Fin k → Fin K)
    (hgood : ∀ i : Fin k, rt.OneBoundaryGoodPair B hpos hE D Kfun h hU yI hyB τ z0
      f (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))))
    (hVavoid : ∀ i : Fin k, Disjoint
      (rt.oneBoundaryVimg hbound hadm sel φ i) (rt.oneBoundaryFroot f))
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ) :
    ∃ xU : Fin k → (↥Uset → W),
      OneBoundaryChoice rt hbound hadm B f xU sel φ yI hyB z0 := by
  classical
  have hrec : ∀ n (hn : n ≤ k), ∃ xU : Fin n → (↥Uset → W),
      PrefixChoice rt hbound hadm B f sel φ yI hyB z0 n hn xU := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨Fin.elim0, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        exact j.elim0
      · intro j
        exact j.elim0
      · intro j
        exact j.elim0
      · intro j
        exact j.elim0
      · intro j
        exact j.elim0
      · intro j
        exact j.elim0
    | succ n ih =>
      intro hn'
      have hn : n ≤ k := Nat.le_of_succ_le hn'
      have hnk : n < k := Nat.lt_of_succ_le hn'
      obtain ⟨xU, hP⟩ := ih hn
      obtain ⟨hlocP, hinjP, hUfP, hUVrootP, hUVintP, hUdisjP⟩ := hP
      let i : Fin k := ⟨n, hnk⟩
      let b : W := φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))
      obtain ⟨hfinj, hfne, hEpos, hmean⟩ := hgood i
      let Vtotal : Finset W := Finset.univ.biUnion
        (fun l : Fin k => rt.oneBoundaryVimg hbound hadm sel φ l)
      let Uprev : Finset W := Finset.univ.biUnion
        (fun l : Fin n => oneBoundaryUimg (xU l))
      let F : Finset W := rt.oneBoundaryVroot hbound hadm φ ∪ Vtotal ∪ Uprev
      have hVimg_card : ∀ l : Fin k,
          (rt.oneBoundaryVimg hbound hadm sel φ l).card ≤
            Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner := by
        intro l
        unfold oneBoundaryVimg
        exact Finset.card_image_le
      have hVroot_card : (rt.oneBoundaryVroot hbound hadm φ).card ≤
          Fintype.card (rt.oneBoundarySmallTree hbound hadm).Root := by
        unfold oneBoundaryVroot
        exact Finset.card_image_le
      have hUimg_card : ∀ l : Fin n,
          (oneBoundaryUimg (xU l)).card ≤ Fintype.card ↥Uset := by
        intro l
        unfold oneBoundaryUimg
        exact Finset.card_image_le
      have hVtotal_card : Vtotal.card ≤
          k * Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner := by
        calc
          Vtotal.card ≤ ∑ l : Fin k,
              (rt.oneBoundaryVimg hbound hadm sel φ l).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _l : Fin k,
              Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner :=
            Finset.sum_le_sum (fun l _ => hVimg_card l)
          _ = k * Fintype.card (rt.oneBoundarySmallTree hbound hadm).Inner := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hUprev_card : Uprev.card ≤ n * Fintype.card ↥Uset := by
        calc
          Uprev.card ≤ ∑ l : Fin n, (oneBoundaryUimg (xU l)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _l : Fin n, Fintype.card ↥Uset :=
            Finset.sum_le_sum (fun l _ => hUimg_card l)
          _ = n * Fintype.card ↥Uset := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hFcard : F.card ≤
          rt.oneBoundaryForbiddenBound (k := k) hbound hadm := by
        have h1 : F.card ≤ (rt.oneBoundaryVroot hbound hadm φ).card +
            Vtotal.card + Uprev.card := by
          calc
            F.card ≤ (rt.oneBoundaryVroot hbound hadm φ ∪ Vtotal).card +
                Uprev.card := Finset.card_union_le _ _
            _ ≤ ((rt.oneBoundaryVroot hbound hadm φ).card + Vtotal.card) +
                Uprev.card := by
              gcongr
              exact Finset.card_union_le _ _
        have h2 : n * Fintype.card ↥Uset ≤ k * Fintype.card ↥Uset :=
          Nat.mul_le_mul_right _ hn
        unfold oneBoundaryForbiddenBound
        omega
      obtain ⟨S, hSpos, hSinj, hSavoid, hSdisj, hSbnd⟩ :=
        rt.oneBoundaryInteriorWeight_exists_packing B hpos hE D hDI Kfun h δ τ c0
          hphase hU yI hyB z0 f b hEpos hmean F
      have hSne : S.Nonempty := by
        by_contra hne
        have h0 : S.card = 0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hne)
        have hb := hSbnd
        rw [h0] at hb
        have hFle : (F.card : ℝ) ≤
            (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) := by
          exact_mod_cast hFcard
        have hδ : 0 ≤ δ := hphase.2.2.1
        have hcast : (Fintype.card ↥Uset : ℝ) ≥ 0 := Nat.cast_nonneg _
        have hFM : (Fintype.card ↥Uset : ℝ) * δ * (F.card : ℝ) ≤
            (Fintype.card ↥Uset : ℝ) * δ *
              (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) := by
          exact mul_le_mul_of_nonneg_left hFle (mul_nonneg hcast hδ)
        have hτ : τ ≤ (Fintype.card ↥Uset : ℝ) * δ *
            (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) := by
          have hb' : τ ≤ (Fintype.card ↥Uset : ℝ) * δ * (F.card : ℝ) := by
            simpa using hb
          exact hb'.trans hFM
        linarith
      obtain ⟨x, hxS⟩ := hSne
      have hxloc : rt.IsLocalEmbedding B x f
          (rt.boundaryRecord Uset yI b z0) :=
        rt.oneBoundaryInteriorWeight_pos_isLocalEmbedding B hpos hE D hDI Kfun h
          δ τ c0 hphase hU yI hyB z0 f b hEpos x (ne_of_gt (hSpos x hxS))
      have hxinj : Function.Injective x := hSinj x hxS
      have hxavoid : Disjoint (Finset.univ.image x) F := hSavoid x hxS
      have hxVroot : Disjoint (oneBoundaryUimg x)
          (rt.oneBoundaryVroot hbound hadm φ) := by
        have hsub : rt.oneBoundaryVroot hbound hadm φ ⊆ F := by
          intro z hz
          simp only [F, Finset.mem_union]
          exact Or.inl (Or.inl hz)
        simpa [oneBoundaryUimg] using hxavoid.mono_right hsub
      have hxVimg : ∀ l : Fin k, Disjoint (oneBoundaryUimg x)
          (rt.oneBoundaryVimg hbound hadm sel φ l) := by
        intro l
        have hsub : rt.oneBoundaryVimg hbound hadm sel φ l ⊆ F := by
          intro z hz
          simp only [F, Vtotal, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inr ⟨l, hz⟩)
        simpa [oneBoundaryUimg] using hxavoid.mono_right hsub
      have hxUprev : ∀ l : Fin n, Disjoint (oneBoundaryUimg x)
          (oneBoundaryUimg (xU l)) := by
        intro l
        have hsub : oneBoundaryUimg (xU l) ⊆ F := by
          intro z hz
          simp only [F, Uprev, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨l, hz⟩
        simpa [oneBoundaryUimg] using hxavoid.mono_right hsub
      have hx_f : Disjoint (oneBoundaryUimg x) (rt.oneBoundaryFroot f) := by
        simpa [oneBoundaryUimg, oneBoundaryFroot] using
          (LeafRootedTree.IsLocalEmbedding.disjoint_image_root rt hxloc)
      let xU' : Fin (n + 1) → (↥Uset → W) := Fin.snoc xU x
      refine ⟨xU', ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        induction j using Fin.lastCases with
        | last =>
          simp only [xU', Fin.snoc_last]
          have hcast : Fin.castLE hn' (Fin.last n) = i := Fin.ext rfl
          rw [hcast]
          exact hxloc
        | cast j =>
          simp only [xU', Fin.snoc_castSucc]
          have hcast : Fin.castLE hn' (Fin.castSucc j) = Fin.castLE hn j :=
            Fin.ext rfl
          rw [hcast]
          exact hlocP j
      · intro j
        induction j using Fin.lastCases with
        | last =>
          simp only [xU', Fin.snoc_last]
          exact hxinj
        | cast j =>
          simp only [xU', Fin.snoc_castSucc]
          exact hinjP j
      · intro j
        induction j using Fin.lastCases with
        | last =>
          simp only [xU', Fin.snoc_last]
          exact hx_f
        | cast j =>
          simp only [xU', Fin.snoc_castSucc]
          exact hUfP j
      · intro j
        induction j using Fin.lastCases with
        | last =>
          simp only [xU', Fin.snoc_last]
          exact hxVroot
        | cast j =>
          simp only [xU', Fin.snoc_castSucc]
          exact hUVrootP j
      · intro j l
        induction j using Fin.lastCases with
        | last =>
          simp only [xU', Fin.snoc_last]
          exact hxVimg l
        | cast j =>
          simp only [xU', Fin.snoc_castSucc]
          exact hUVintP j l
      · intro j l hjl
        induction j using Fin.lastCases with
        | last =>
          induction l using Fin.lastCases with
          | last =>
            exfalso
            exact hjl rfl
          | cast l =>
            simp only [xU', Fin.snoc_last, Fin.snoc_castSucc]
            exact hxUprev l
        | cast j =>
          induction l using Fin.lastCases with
          | last =>
            simp only [xU', Fin.snoc_castSucc, Fin.snoc_last]
            exact (hxUprev j).symm
          | cast l =>
            simp only [xU', Fin.snoc_castSucc, Fin.snoc_castSucc]
            apply hUdisjP j l
            intro h
            exact hjl (congrArg Fin.castSucc h)
  have hk := hrec k le_rfl
  obtain ⟨xU, hP⟩ := hk
  refine ⟨xU, ?_⟩
  obtain ⟨hloc, hinj, hUf, hUVroot, hUVint, hUdisj⟩ := hP
  refine ⟨?_, hinj, hUf, hUVroot, hUVint, hUdisj⟩
  intro i
  have hcast : Fin.castLE (le_refl k) i = i := Fin.ext rfl
  simpa [hcast] using hloc i

set_option maxHeartbeats 1000000 in
/-- `k` eligible copies of a registration group produce a contradiction with
the no-copy assumption. -/
lemma eligible_count_contradiction {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (sel : Fin k → Fin K)
    (hk : 0 < k) (hsel_inj : Function.Injective sel)
    (hf_inj : Function.Injective f)
    (hrootAvoid : Disjoint (rt.oneBoundaryVroot hbound hadm φ)
      (rt.oneBoundaryFroot f))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ)
    (hφ_col : ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (hgood : ∀ i : Fin k, rt.OneBoundaryGoodPair B hpos hE D Kfun h hU yI hyB τ z0
      f (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))))
    (hVavoid : ∀ i : Fin k, Disjoint
      (rt.oneBoundaryVimg hbound hadm sel φ i) (rt.oneBoundaryFroot f))
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B) :
    False := by
  obtain ⟨xU, hchoice⟩ := rt.exists_prefixChoice hbound hadm B hpos hE D hDI
    Kfun h δ τ c0 hphase hU yI hyB z0 f φ sel hgood hVavoid hM
  exact rt.eligible_count_le_of_choice hbound hadm hUI B f xU sel φ yI hyB z0
    hk hsel_inj hf_inj hrootAvoid hVavoid hφ hφ_col hchoice hnoCopy

/-- A copy index of a registration group is eligible if its `(f, b)` pair is
good and its `V`-interior avoids `f`. -/
def OneBoundaryEligible {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (i : Fin K) : Prop :=
  rt.OneBoundaryGoodPair B hpos hE D Kfun h hU yI hyB τ z0 f
      (φ (Sum.inr (i, rt.oneBoundaryInner hbound hadm))) ∧
    Disjoint (rt.oneBoundaryCopyVimg hbound hadm φ i) (rt.oneBoundaryFroot f)

/-- The set of eligible copies of a registration group. -/
noncomputable def OneBoundaryEligibleSet {Uset : Finset V} {K : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost W) (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (τ : ℝ)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W) :
    Finset (Fin K) := by
  classical
  exact Finset.univ.filter (fun i : Fin K =>
    OneBoundaryEligible rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ i)

set_option maxHeartbeats 1000000 in
/-- Each registration group has at most `k-1` eligible copies. -/
lemma eligible_card_le {Uset : Finset V} {K k : ℕ} {lam : ℝ}
    (hbound : (rt.Bset Uset).card = 1) (hadm : rt.IsAdmissible lam)
    (hUI : Uset ⊆ rt.I) (B : BipartiteHost W)
    (hpos : ∀ v : W, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : (J : Finset V) → RootKernel (U := W) rt J)
    (h : rt.PhaseWeights W) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI Kfun h δ τ c0)
    (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (z0 : ↥(rt.Bset Uset \ {yI.1}) → W)
    (f : ↥(rt.Rset Uset) → W)
    (φ : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K → W)
    (hk : 0 < k)
    (hf_inj : Function.Injective f)
    (hrootAvoid : Disjoint (rt.oneBoundaryVroot hbound hadm φ)
      (rt.oneBoundaryFroot f))
    (hφ : (rt.oneBoundarySmallTree hbound hadm).IsClassCopy K B φ)
    (hφ_col : ∀ x : (rt.oneBoundarySmallTree hbound hadm).BlowupVertex K,
      B.colour (φ x) = rt.colour (rt.smallBlowupToBig hbound hadm x))
    (hM : (Fintype.card ↥Uset : ℝ) * δ *
        (rt.oneBoundaryForbiddenBound (k := k) hbound hadm : ℝ) < τ)
    (hnoCopy : ¬ HasClassPreservingCopy rt k B) :
    (OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ).card
      ≤ k - 1 := by
  classical
  let s : Finset (Fin K) :=
    OneBoundaryEligibleSet rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ
  change s.card ≤ k - 1
  by_contra hle
  have hcard : k ≤ s.card := by omega
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ ↥t := (Finset.equivFinOfCardEq htcard).symm
  let sel : Fin k → Fin K := fun i => (e i).1
  have hsel_inj : Function.Injective sel := by
    intro i j hij
    have hsub : e i = e j := Subtype.ext hij
    exact e.injective hsub
  have hsel_mem : ∀ i : Fin k, sel i ∈ s := by
    intro i
    exact hts (e i).2
  have hgood : ∀ i : Fin k, rt.OneBoundaryGoodPair B hpos hE D Kfun h hU yI hyB τ z0
      f (φ (Sum.inr (sel i, rt.oneBoundaryInner hbound hadm))) := by
    intro i
    have hmem : sel i ∈ Finset.univ.filter (fun j : Fin K =>
        OneBoundaryEligible rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ j) := by
      simpa [s, OneBoundaryEligibleSet] using hsel_mem i
    exact (Finset.mem_filter.mp hmem).2.1
  have hVavoid : ∀ i : Fin k, Disjoint
      (rt.oneBoundaryVimg hbound hadm sel φ i) (rt.oneBoundaryFroot f) := by
    intro i
    have hmem : sel i ∈ Finset.univ.filter (fun j : Fin K =>
        OneBoundaryEligible rt hbound hadm B hpos hE D Kfun h hU yI hyB τ z0 f φ j) := by
      simpa [s, OneBoundaryEligibleSet] using hsel_mem i
    have h := (Finset.mem_filter.mp hmem).2.2
    simpa [rt.oneBoundaryVimg_eq_copyVimg] using h
  exact rt.eligible_count_contradiction hbound hadm hUI B hpos hE D hDI Kfun h δ τ c0
    hphase hU yI hyB z0 f φ sel hk hsel_inj hf_inj hrootAvoid hφ hφ_col hgood hVavoid
    hM hnoCopy

end LeafRootedTree

end LeafCondition
