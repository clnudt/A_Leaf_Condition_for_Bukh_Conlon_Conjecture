import LeafCondition.PhaseDefs
import LeafCondition.Packing
import LeafCondition.EmbeddingDefs
import Mathlib

/-!
# Terminal phase

The `D = ∅` phase of the induction, its terminal weights, and the packing
argument used to finish the proof of the embedding proposition.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The (conditional) weight of a terminal interior map `f : I → U`. -/
noncomputable def terminalWeight (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U)
    (f : ↥rt.I → U) : ℝ :=
  (∑ ω ∈ rt.localEvent (D := ∅) rt.I_mem_components_empty w xB with ω.1 = f,
      (rt.innerPhaseLaw B hpos hE ∅ K).mass ω *
        h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω)) /
    (rt.innerPhaseLaw B hpos hE ∅ K).prob
      (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)

lemma sum_terminalWeight (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U) :
    (∑ f : ↥rt.I → U, rt.terminalWeight B hpos hE K h w xB f) =
      (rt.innerPhaseLaw B hpos hE ∅ K).condExpect
        (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
        (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω)) := by
  classical
  unfold terminalWeight
  rw [← Finset.sum_div]
  rw [Finset.sum_fiberwise]
  rfl

lemma terminalWeight_atom (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U)
    (v : ↥rt.I) (a : U) :
    (∑ f : ↥rt.I → U,
        if f v = a then rt.terminalWeight B hpos hE K h w xB f else 0) =
      (rt.innerPhaseLaw B hpos hE ∅ K).condExpect
        (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
        (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω) *
          (if rt.localX rt.I_mem_components_empty ω v = a then 1 else 0)) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE ∅ K
  let s := rt.localEvent (D := ∅) rt.I_mem_components_empty w xB
  let D := p.prob s
  let term : rt.Sample U → ℝ := fun ω =>
    p.mass ω * h rt.I (rt.localX rt.I_mem_components_empty ω)
      (rt.localW rt.I ω) (rt.localB rt.I ω)
  let num : (↥rt.I → U) → ℝ := fun f => ∑ ω ∈ s with ω.1 = f, term ω
  have hfib : ∀ f : ↥rt.I → U,
      (if f v = a then num f else 0) =
        ∑ ω ∈ s with ω.1 = f, (if ω.1 v = a then term ω else 0) := by
    intro f
    by_cases hfa : f v = a
    · rw [if_pos hfa]
      apply Finset.sum_congr rfl
      intro ω hω
      have hω1 : ω.1 = f := (Finset.mem_filter.mp hω).2
      simp [hω1, hfa]
    · rw [if_neg hfa]
      symm
      apply Finset.sum_eq_zero
      intro ω hω
      have hω1 : ω.1 = f := (Finset.mem_filter.mp hω).2
      simp [hω1, hfa]
  have hnum : (∑ f : ↥rt.I → U, if f v = a then num f else 0) =
      ∑ ω ∈ s, (if ω.1 v = a then term ω else 0) := by
    calc
      (∑ f : ↥rt.I → U, if f v = a then num f else 0)
          = ∑ f : ↥rt.I → U,
              ∑ ω ∈ s with ω.1 = f, (if ω.1 v = a then term ω else 0) := by
            apply Finset.sum_congr rfl
            intro f _
            exact hfib f
      _ = ∑ ω ∈ s, (if ω.1 v = a then term ω else 0) :=
            Finset.sum_fiberwise s (fun ω : rt.Sample U => ω.1)
              (fun ω => if ω.1 v = a then term ω else 0)
  unfold terminalWeight
  have hdivpull : ∀ f : ↥rt.I → U,
      (if f v = a then num f / D else 0) =
        (if f v = a then num f else 0) / D := by
    intro f
    by_cases h : f v = a <;> simp [h]
  calc
    (∑ f : ↥rt.I → U, if f v = a then num f / D else 0)
        = (∑ f : ↥rt.I → U, if f v = a then num f else 0) / D := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro f _
            exact hdivpull f
    _ = (∑ ω ∈ s, (if ω.1 v = a then term ω else 0)) / D := by rw [hnum]
    _ = p.condExpect s (fun ω =>
          h rt.I (rt.localX rt.I_mem_components_empty ω)
            (rt.localW rt.I ω) (rt.localB rt.I ω) *
          (if rt.localX rt.I_mem_components_empty ω v = a then 1 else 0)) := by
            rw [FinProb.condExpect]
            congr 1
            apply Finset.sum_congr rfl
            intro ω hω
            have hx : rt.localX rt.I_mem_components_empty ω = ω.1 := rt.localX_I ω
            rw [hx]
            by_cases hωa : ω.1 v = a
            · rw [if_pos hωa, if_pos hωa]
              simp only [term, mul_one]
              rw [hx]
            · rw [if_neg hωa, if_neg hωa]
              simp

lemma terminalWeight_nonneg (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U)
    (hsupp : rt.phaseSupport B ∅ h)
    (hprob : 0 < (rt.innerPhaseLaw B hpos hE ∅ K).prob
      (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB))
    (f : ↥rt.I → U) :
    0 ≤ rt.terminalWeight B hpos hE K h w xB f := by
  classical
  unfold terminalWeight
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg
      ((rt.innerPhaseLaw B hpos hE ∅ K).nonneg ω)
      ((hsupp rt.I rt.I_mem_components_empty
        (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω)).1)
  · exact le_of_lt hprob

lemma terminalWeight_support (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U)
    (hsupp : rt.phaseSupport B ∅ h)
    {f : ↥rt.I → U}
    (hf : rt.terminalWeight B hpos hE K h w xB f ≠ 0) :
    rt.IsLocalEmbedding B f w xB := by
  classical
  let p := rt.innerPhaseLaw B hpos hE ∅ K
  let s := rt.localEvent (D := ∅) rt.I_mem_components_empty w xB
  let term : rt.Sample U → ℝ := fun ω =>
    p.mass ω * h rt.I (rt.localX rt.I_mem_components_empty ω)
      (rt.localW rt.I ω) (rt.localB rt.I ω)
  have hnum_ne : (∑ ω ∈ s with ω.1 = f, term ω) ≠ 0 := by
    intro hzero
    apply hf
    unfold terminalWeight
    rw [hzero, zero_div]
  obtain ⟨ω, hω, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum_ne
  have hωs : ω ∈ s := (Finset.mem_filter.mp hω).1
  have hωf : ω.1 = f := (Finset.mem_filter.mp hω).2
  have hωs' := (Finset.mem_filter.mp hωs).2
  have hhlen : 0 < h rt.I (rt.localX rt.I_mem_components_empty ω)
      (rt.localW rt.I ω) (rt.localB rt.I ω) := by
    have hh_nonneg : 0 ≤ h rt.I (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω) :=
      (hsupp rt.I rt.I_mem_components_empty
        (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω)).1
    have hh_ne : h rt.I (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω) ≠ 0 := by
      intro hh0
      apply hterm
      simp [term, hh0]
    exact lt_of_le_of_ne hh_nonneg (Ne.symm hh_ne)
  have hloc := (hsupp rt.I rt.I_mem_components_empty
    (rt.localX rt.I_mem_components_empty ω)
    (rt.localW rt.I ω) (rt.localB rt.I ω)).2.2 hhlen
  simpa [rt.localX_I, hωf, hωs'.1, hωs'.2] using hloc

lemma terminalWeight_packing (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U)
    (δ τ : ℝ) (k : ℕ)
    (hsupp : rt.phaseSupport B ∅ h)
    (hδpos : 0 < δ) (hτ : 0 < τ)
    (hmean : τ ≤ (rt.innerPhaseLaw B hpos hE ∅ K).condExpect
      (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
      (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω)))
    (hatom : ∀ (v : ↥rt.I) (a : U),
      (rt.innerPhaseLaw B hpos hE ∅ K).condExpect
        (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
        (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω) *
          (if rt.localX rt.I_mem_components_empty ω v = a then 1 else 0)) ≤ δ)
    (hpack : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (k : ℝ) +
      (Fintype.card ↥rt.I : ℝ) * δ *
        (Finset.univ.image (fun r : rt.Root => rt.rootImage w r)).card ≤ τ) :
    ∃ S : Finset (↥rt.I → U),
      (∀ f ∈ S, 0 < rt.terminalWeight B hpos hE K h w xB f) ∧
      (∀ f ∈ S, Function.Injective f) ∧
      (∀ f ∈ S, Disjoint (Finset.univ.image f)
        (Finset.univ.image (fun r : rt.Root => rt.rootImage w r))) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (Finset.univ.image f) (Finset.univ.image g)) ∧
      (k : ℝ) ≤ (S.card : ℝ) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE ∅ K
  let s := rt.localEvent (D := ∅) rt.I_mem_components_empty w xB
  let F : Finset U := Finset.univ.image (fun r : rt.Root => rt.rootImage w r)
  have hprob : 0 < p.prob s := by
    by_contra hnot
    have hle : p.prob s ≤ 0 := le_of_not_gt hnot
    have hnonneg : 0 ≤ p.prob s := p.prob_nonneg s
    have hzero : p.prob s = 0 := le_antisymm hle hnonneg
    have hcond : p.condExpect s (fun ω =>
        h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω)) = 0 := by
      unfold FinProb.condExpect
      rw [hzero, div_zero]
    linarith
  haveI : Nonempty ↥rt.I :=
    Finset.nonempty_coe_sort.mpr (by simpa [LeafRootedTree.I] using rt.I_nonempty)
  have htotal : τ ≤ ∑ f : ↥rt.I → U,
      rt.terminalWeight B hpos hE K h w xB f := by
    rw [rt.sum_terminalWeight]
    exact hmean
  have hatom' : ∀ (v : ↥rt.I) (a : U),
      (∑ f : ↥rt.I → U,
        if f v = a then rt.terminalWeight B hpos hE K h w xB f else 0) ≤ δ := by
    intro v a
    rw [rt.terminalWeight_atom]
    exact hatom v a
  have hnonneg : ∀ f : ↥rt.I → U,
      0 ≤ rt.terminalWeight B hpos hE K h w xB f :=
    fun f => rt.terminalWeight_nonneg B hpos hE K h w xB hsupp hprob f
  have hsup : ∀ f : ↥rt.I → U,
      rt.terminalWeight B hpos hE K h w xB f ≠ 0 → Function.Injective f := by
    intro f hf
    exact (rt.terminalWeight_support B hpos hE K h w xB hsupp hf).injective
  obtain ⟨S, hSpos, hSinj, hSF, hSdisj, hSbound⟩ :=
    exists_packing (J := ↥rt.I)
      (w := rt.terminalWeight B hpos hE K h w xB) (F := F)
      (τ := τ) (δ := δ) hnonneg hτ htotal hatom' hsup
  have hmpos : 0 < (Fintype.card ↥rt.I : ℝ) ^ 2 * δ := by positivity
  have hk_le : (k : ℝ) ≤ (S.card : ℝ) := by
    have h1 : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (k : ℝ) ≤
        (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (S.card : ℝ) := by
      nlinarith [hSbound, hpack]
    exact (mul_le_mul_iff_of_pos_left hmpos).mp h1
  refine ⟨S, hSpos, hSinj, ?_, hSdisj, hk_le⟩
  simpa [F] using hSF

lemma exists_blowup_copy_of_disjoint_family (B : BipartiteHost U)
    (w : ↥(rt.Rset rt.I) → U) (xB : ↥(rt.Bset rt.I) → U)
    (hw_inj : Function.Injective (rt.extendW w))
    (S : Finset (↥rt.I → U))
    (hS_inj : ∀ f ∈ S, Function.Injective f)
    (hS_loc : ∀ f ∈ S, rt.IsLocalEmbedding B f w xB)
    (hS_F : ∀ f ∈ S, Disjoint (Finset.univ.image f)
      (Finset.univ.image (fun r : rt.Root => rt.rootImage w r)))
    (hS_disj : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      Disjoint (Finset.univ.image f) (Finset.univ.image g))
    (k : ℕ) (hk : 0 < k) (hkS : k ≤ S.card) :
    HasClassPreservingCopy rt k B := by
  classical
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hkS
  have hcard : Fintype.card ↥S' = k := by rw [Fintype.card_coe, hS'card]
  let e : ↥S' ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let sel : Fin k → (↥rt.I → U) := fun i => (e.symm i).1
  have hSel_mem : ∀ i, sel i ∈ S := fun i => hS'sub (e.symm i).2
  have hSel_inj : Function.Injective sel := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  let rootToRset : rt.Root → ↥(rt.Rset rt.I) := fun r =>
    ⟨r.1, by rw [rt.Rset_I_eq]; exact r.2⟩
  let phi : rt.BlowupVertex k → U
    | Sum.inl r => rt.rootImage w r
    | Sum.inr p => sel p.1 p.2
  refine ⟨phi, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases x with r | ⟨i, v⟩ <;> rcases y with s | ⟨j, u⟩ <;> dsimp [phi] at hxy
    · have h : (⟨r.1, r.2⟩ : ↥rt.R) = ⟨s.1, s.2⟩ := hw_inj hxy
      have hrs : r = s := Subtype.ext (congrArg Subtype.val h)
      exact congrArg Sum.inl hrs
    · exfalso
      have hmem : rt.rootImage w r ∈
          Finset.univ.image (fun r : rt.Root => rt.rootImage w r) :=
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
      have hmem2 : rt.rootImage w r ∈ Finset.univ.image (sel j) := by
        rw [hxy]
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
      exact (Finset.disjoint_left.mp (hS_F (sel j) (hSel_mem j))) hmem2 hmem
    · exfalso
      have hmem : rt.rootImage w s ∈
          Finset.univ.image (fun r : rt.Root => rt.rootImage w r) :=
        Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      have hmem2 : rt.rootImage w s ∈ Finset.univ.image (sel i) := by
        rw [← hxy]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      exact (Finset.disjoint_left.mp (hS_F (sel i) (hSel_mem i))) hmem2 hmem
    · by_cases hij : i = j
      · subst j
        have huv : v = u := (hS_inj (sel i) (hSel_mem i)) hxy
        exact congrArg (fun v => Sum.inr (i, v)) huv
      · exfalso
        have hdisj := hS_disj (sel i) (hSel_mem i) (sel j) (hSel_mem j)
          (fun h => hij (hSel_inj h))
        have hmem1 : sel i v ∈ Finset.univ.image (sel i) :=
          Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
        have hmem2 : sel i v ∈ Finset.univ.image (sel j) := by
          rw [hxy]
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
        exact (Finset.disjoint_left.mp hdisj) hmem1 hmem2
  · intro x y hxy
    rcases x with r | ⟨i, v⟩ <;> rcases y with s | ⟨j, u⟩
    · exact hxy.elim
    · have hadj : rt.G.Adj r.1 u.1 := hxy
      have hloc := hS_loc (sel j) (hSel_mem j)
      have hlocal_edge : rt.G.Adj
          (rt.localVertex (sel j) w xB (Sum.inr (Sum.inl (rootToRset r))))
          (rt.localVertex (sel j) w xB (Sum.inl u)) := by
        change rt.G.Adj r.1 u.1
        exact hadj
      have hB := hloc.2.1 (Sum.inr (Sum.inl (rootToRset r))) (Sum.inl u) hlocal_edge
      dsimp [phi]
      change B.G.Adj (rt.localFun (sel j) w xB (Sum.inr (Sum.inl (rootToRset r))))
        (rt.localFun (sel j) w xB (Sum.inl u))
      exact hB
    · have hadj : rt.G.Adj v.1 s.1 := hxy
      have hloc := hS_loc (sel i) (hSel_mem i)
      have hlocal_edge : rt.G.Adj
          (rt.localVertex (sel i) w xB (Sum.inl v))
          (rt.localVertex (sel i) w xB (Sum.inr (Sum.inl (rootToRset s)))) := by
        change rt.G.Adj v.1 s.1
        exact hadj
      have hB := hloc.2.1 (Sum.inl v) (Sum.inr (Sum.inl (rootToRset s))) hlocal_edge
      dsimp [phi]
      change B.G.Adj (rt.localFun (sel i) w xB (Sum.inl v))
        (rt.localFun (sel i) w xB (Sum.inr (Sum.inl (rootToRset s))))
      exact hB
    · rcases hxy with ⟨hij, hadj⟩
      simp only [Prod.fst, Prod.snd] at hij hadj
      subst j
      have hloc := hS_loc (sel i) (hSel_mem i)
      have hlocal_edge : rt.G.Adj
          (rt.localVertex (sel i) w xB (Sum.inl v))
          (rt.localVertex (sel i) w xB (Sum.inl u)) := by
        change rt.G.Adj v.1 u.1
        exact hadj
      have hB := hloc.2.1 (Sum.inl v) (Sum.inl u) hlocal_edge
      dsimp [phi]
      change B.G.Adj (rt.localFun (sel i) w xB (Sum.inl v))
        (rt.localFun (sel i) w xB (Sum.inl u))
      exact hB
  · intro x
    rcases x with r | ⟨i, v⟩
    · let i0 : Fin k := ⟨0, hk⟩
      have hloc := hS_loc (sel i0) (hSel_mem i0)
      have hcol := hloc.2.2 (Sum.inr (Sum.inl (rootToRset r)))
      dsimp [phi]
      change B.colour (rt.localFun (sel i0) w xB (Sum.inr (Sum.inl (rootToRset r)))) =
        rt.colour (rt.localVertex (sel i0) w xB (Sum.inr (Sum.inl (rootToRset r))))
      exact hcol
    · have hloc := hS_loc (sel i) (hSel_mem i)
      have hcol := hloc.2.2 (Sum.inl v)
      dsimp [phi]
      change B.colour (rt.localFun (sel i) w xB (Sum.inl v)) =
        rt.colour (rt.localVertex (sel i) w xB (Sum.inl v))
      exact hcol

lemma root_injective_of_phaseCoords (ω : rt.Sample U)
    (h : Function.Injective (rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω)) :
    Function.Injective (rt.extendW (rt.localW rt.I ω)) := by
  have hroot_inj : Function.Injective ω.2 := by
    intro r1 r2 h12
    have hR0 : rt.Rset (rt.I \ ∅) = rt.R := by simpa using rt.Rset_I_eq
    let r1'' : ↥(rt.Rset (rt.I \ ∅)) := ⟨r1.1, by rw [hR0]; exact r1.2⟩
    let r2'' : ↥(rt.Rset (rt.I \ ∅)) := ⟨r2.1, by rw [hR0]; exact r2.2⟩
    have hcoords : rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω (Sum.inr r1'') =
        rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω (Sum.inr r2'') := by
      have h1 : rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω (Sum.inr r1'') = ω.2 r1 := by
        apply congrArg ω.2
        exact Subtype.ext rfl
      have h2 : rt.phaseCoords (D := ∅) (Finset.empty_subset rt.I) ω (Sum.inr r2'') = ω.2 r2 := by
        apply congrArg ω.2
        exact Subtype.ext rfl
      rw [h1, h2, h12]
    have := h hcoords
    have hr'' : r1'' = r2'' := Sum.inr.inj this
    have hval : r1.1 = r2.1 := congrArg (fun x : ↥(rt.Rset (rt.I \ ∅)) => x.1) hr''
    exact Subtype.ext hval
  have hext : rt.extendW (rt.localW rt.I ω) = ω.2 := by
    change rt.extendW (rt.restrictW ω.2 rt.I) = ω.2
    exact rt.extendW_restrictW ω.2
  rw [hext]
  exact hroot_inj

theorem terminalPhaseCopy (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : (J : Finset V) → (↥J → U) → (↥(rt.Rset J) → U) →
      (↥(rt.Bset J) → U) → ℝ)
    (δ τ c0 : ℝ) (k : ℕ)
    (hphase : rt.IsPhase B hpos hE ∅ (Finset.empty_subset rt.I) K h δ τ c0)
    (hk : 0 < k) (hδpos : 0 < δ)
    (hpack : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (k : ℝ) +
      (Fintype.card ↥rt.I : ℝ) * δ * (rt.R.card : ℝ) ≤ τ) :
    HasClassPreservingCopy rt k B := by
  classical
  rcases hphase with ⟨hτpos, hc0pos, hδnonneg, hsupp, hatom_phase, hc0le⟩
  let p := rt.innerPhaseLaw B hpos hE ∅ K
  let E := rt.phaseEvent B hpos hE ∅ (Finset.empty_subset rt.I) K h τ
  have hEprob : 0 < p.prob E := lt_of_lt_of_le hc0pos hc0le
  have hEne : E.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : p.prob E = 0 := by simp [FinProb.prob, hne]
    linarith
  obtain ⟨ω, hωE⟩ := hEne
  have hpred := (Finset.mem_filter.mp hωE).2
  let w := rt.localW rt.I ω
  let xB := rt.localB rt.I ω
  have hmean_phase : τ ≤ rt.phaseMean (J := rt.I) B hpos hE ∅ K h rt.I_mem_components_empty w xB :=
    hpred.2 rt.I rt.I_mem_components_empty
  have hmean : τ ≤ p.condExpect (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
      (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω)) := by
    change τ ≤ (rt.innerPhaseLaw B hpos hE ∅ K).condExpect
      (rt.localEvent (D := ∅) rt.I_mem_components_empty
        (rt.localW rt.I ω) (rt.localB rt.I ω))
      (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
        (rt.localW rt.I ω) (rt.localB rt.I ω)) at hmean_phase
    simpa [p, w, xB] using hmean_phase
  have hprob : 0 < p.prob (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB) := by
    by_contra hnot
    have hle : p.prob (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB) ≤ 0 :=
      le_of_not_gt hnot
    have hnonneg : 0 ≤ p.prob (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB) :=
      p.prob_nonneg _
    have hzero : p.prob (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB) = 0 :=
      le_antisymm hle hnonneg
    have hcond : p.condExpect (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
        (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω)) = 0 := by
      unfold FinProb.condExpect
      rw [hzero, div_zero]
    linarith
  have hatom : ∀ (v : ↥rt.I) (a : U),
      p.condExpect (rt.localEvent (D := ∅) rt.I_mem_components_empty w xB)
        (fun ω => h rt.I (rt.localX rt.I_mem_components_empty ω)
          (rt.localW rt.I ω) (rt.localB rt.I ω) *
          (if rt.localX rt.I_mem_components_empty ω v = a then 1 else 0)) ≤ δ := by
    intro v a
    exact hatom_phase rt.I rt.I_mem_components_empty w xB hprob v a
  have hw_inj : Function.Injective (rt.extendW w) := by
    have h := rt.root_injective_of_phaseCoords ω hpred.1
    simpa [w] using h
  have hRcard : Fintype.card rt.Root = rt.R.card := by
    change Fintype.card ↥rt.R = rt.R.card
    exact Fintype.card_coe rt.R
  have hFcard : ((Finset.univ.image (fun r : rt.Root => rt.rootImage w r)).card : ℝ) ≤
      (rt.R.card : ℝ) := by
    have hle : (Finset.univ.image (fun r : rt.Root => rt.rootImage w r)).card ≤
        Fintype.card rt.Root := by
      simpa using Finset.card_image_le (s := Finset.univ)
        (f := fun r : rt.Root => rt.rootImage w r)
    have hle' : (Finset.univ.image (fun r : rt.Root => rt.rootImage w r)).card ≤ rt.R.card := by
      simpa [hRcard] using hle
    exact_mod_cast hle'
  have hpack' : (Fintype.card ↥rt.I : ℝ) ^ 2 * δ * (k : ℝ) +
      (Fintype.card ↥rt.I : ℝ) * δ *
        ((Finset.univ.image (fun r : rt.Root => rt.rootImage w r)).card : ℝ) ≤ τ := by
    have hmul : (Fintype.card ↥rt.I : ℝ) * δ *
        ((Finset.univ.image (fun r : rt.Root => rt.rootImage w r)).card : ℝ) ≤
        (Fintype.card ↥rt.I : ℝ) * δ * (rt.R.card : ℝ) := by
      apply mul_le_mul_of_nonneg_left hFcard
      positivity
    nlinarith [hpack, hmul]
  obtain ⟨S, hSpos, hSinj, hSF, hSdisj, hkS⟩ :=
    rt.terminalWeight_packing B hpos hE K h w xB δ τ k hsupp hδpos hτpos
      (by simpa [p, w, xB] using hmean) (by simpa [p, w, xB] using hatom) hpack'
  have hS_loc : ∀ f ∈ S, rt.IsLocalEmbedding B f w xB := by
    intro f hf
    exact rt.terminalWeight_support B hpos hE K h w xB hsupp (ne_of_gt (hSpos f hf))
  have hkS_nat : k ≤ S.card := by exact_mod_cast hkS
  exact rt.exists_blowup_copy_of_disjoint_family B w xB hw_inj S hSinj hS_loc hSF hSdisj
    k hk hkS_nat

end LeafRootedTree

end LeafCondition
