import LeafCondition.EmbeddingDefs
import LeafCondition.HostBounds
import LeafCondition.TreeCounts
import Mathlib

/-!
# The star base case of Proposition 2.8

When `m = 1` the leaf-rooted tree is a star: its unique non-root vertex `c` is
adjacent to every root.  In that case a class-preserving copy of the `k`-fold
rooted blow-up is exactly a copy of `K_{r,k}` with the two sides placed in the
prescribed colour classes.  We obtain it by the Kővári–Sós–Turán double count.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

section TreeHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- With `m = 1`, the unique non-root vertex `c` satisfies `v = c` for all `v ∈ I`. -/
lemma eq_center_of_mem_I {c : V} (hI : rt.I = {c}) {v : V} (hv : v ∈ rt.I) : v = c := by
  rw [hI] at hv
  simpa using hv

/-- Every root is adjacent to the unique non-root vertex. -/
lemma root_adj_center {c : V} (hI : rt.I = {c}) {r : V} (hr : r ∈ rt.R) :
    rt.G.Adj r c := by
  classical
  have hdeg : rt.G.degree r = 1 := by
    have h := (rt.roots_iff_deg_one r).mp hr
    exact (nbrs_card_eq_degree rt.G r).symm.trans (by simpa [deg] using h)
  obtain ⟨n, hrn, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  by_cases hnR : n ∈ rt.R
  · exact absurd hrn (rt.R_independent hr hnR)
  · have hnI : n ∈ rt.I := by
      rw [mem_I]
      exact hnR
    have hnc : n = c := rt.eq_center_of_mem_I hI hnI
    rw [← hnc]
    exact hrn

/-- The unique non-root vertex is adjacent to all roots. -/
lemma dR_center {c : V} (hI : rt.I = {c}) : rt.dR c = rt.R.card := by
  classical
  have hset : nbrsIn rt.G c rt.R = rt.R := by
    ext r
    rw [mem_nbrsIn]
    constructor
    · exact fun h => h.2
    · intro hr
      exact ⟨(rt.root_adj_center hI hr).symm, hr⟩
  rw [dR, hset]

/-- The root set together with the unique non-root vertex is everything. -/
lemma R_union_center {c : V} (hI : rt.I = {c}) :
    rt.R ∪ ({c} : Finset V) = Finset.univ := by
  rw [← hI]
  exact rt.univ_eq_union

/-- The edge count of `T_R ∪ {c}` is the total number of edges. -/
lemma eS_center {c : V} (hI : rt.I = {c}) : rt.eS {c} = (rt.eT : ℝ) := by
  classical
  unfold eS eT
  rw [rt.R_union_center hI]
  unfold edgesIn
  rw [twoEdgesIn_univ]
  push_cast
  ring

/-- When `m = 1`, the number of edges is the number of roots. -/
lemma eT_eq_R_card_of_m_eq_one (hm : rt.m = 1) : rt.eT = rt.R.card := by
  have h := rt.eT_eq
  rw [hm] at h
  omega

/-- Admissibility bounds the number of roots by `λ` when `m = 1`. -/
lemma R_card_le_of_admissible {c : V} (hm : rt.m = 1) (hI : rt.I = {c})
    {lam : ℝ} (hadm : rt.IsAdmissible lam) : (rt.R.card : ℝ) ≤ lam := by
  classical
  have hcI : c ∈ rt.I := by
    rw [hI]
    simp
  have hsubset : ({c} : Finset V) ⊆ rt.I := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact hcI
  have hne : ({c} : Finset V).Nonempty := Finset.singleton_nonempty c
  have hconn : (rt.G.induce (({c} : Finset V) : Set V)).Connected := by
    have : Nonempty ↥(({c} : Finset V) : Set V) := ⟨⟨c, by simp⟩⟩
    have : Subsingleton ↥(({c} : Finset V) : Set V) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = c := by
        have h := x.2
        simpa only [Finset.mem_coe, Finset.mem_singleton] using h
      have hy : y.1 = c := by
        have h := y.2
        simpa only [Finset.mem_coe, Finset.mem_singleton] using h
      exact hx.trans hy.symm
    exact SimpleGraph.Connected.of_subsingleton
  have hadmC := hadm.2.2 ({c} : Finset V) hsubset hne hconn
  have hcardC : (({c} : Finset V).card : ℝ) = 1 := by simp
  rw [hcardC, mul_one] at hadmC
  have heS : rt.eS {c} = (rt.R.card : ℝ) := by
    rw [rt.eS_center hI, rt.eT_eq_R_card_of_m_eq_one hm]
  rw [heS] at hadmC
  exact hadmC

/-- When `m = 1`, the inner vertex type is a subsingleton. -/
lemma inner_subsingleton {c : V} (hI : rt.I = {c}) : Subsingleton rt.Inner := by
  constructor
  intro x y
  apply Subtype.ext
  have hx : x.1 = c := rt.eq_center_of_mem_I hI x.2
  have hy : y.1 = c := rt.eq_center_of_mem_I hI y.2
  exact hx.trans hy.symm

end LeafRootedTree

end TreeHelpers

section TupleCounting

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Ordered `r`-tuples of distinct vertices of a finset, encoded as embeddings
`Fin r ↪ W` whose range lies in the finset. -/
noncomputable def tupleSet (X : Finset W) (r : ℕ) : Finset (Fin r ↪ W) :=
  Finset.univ.filter (fun f => ∀ i, f i ∈ X)

lemma mem_tupleSet {X : Finset W} {r : ℕ} {f : Fin r ↪ W} :
    f ∈ tupleSet X r ↔ ∀ i, f i ∈ X := by
  classical
  simp [tupleSet]

/-- The number of ordered `r`-tuples of distinct elements of `X` is the falling
factorial `|X|(|X|-1)⋯(|X|-r+1)`. -/
lemma card_tupleSet (X : Finset W) (r : ℕ) :
    (tupleSet X r).card = X.card.descFactorial r := by
  classical
  let e : { f : Fin r ↪ W // f ∈ tupleSet X r } ≃ (Fin r ↪ ↥X) :=
    { toFun := fun f =>
        { toFun := fun i => ⟨f.1 i, (mem_tupleSet.mp f.2) i⟩
          inj' := fun i j h => f.1.injective (congrArg Subtype.val h) }
      invFun := fun g =>
        ⟨{ toFun := fun i => (g i).1
           inj' := fun i j h => g.injective (Subtype.ext h) }, by
             rw [mem_tupleSet]
             intro i
             exact (g i).2⟩
      left_inv := by
        intro f
        apply Subtype.ext
        ext i
        rfl
      right_inv := by
        intro g
        ext i
        rfl }
  have hcard : (tupleSet X r).card = Fintype.card { f : Fin r ↪ W // f ∈ tupleSet X r } :=
    (Fintype.card_coe (tupleSet X r)).symm
  rw [hcard, Fintype.card_congr e, Fintype.card_embedding_eq]
  simp [Fintype.card_coe]

end TupleCounting

section MainTheorem

variable {V : Type v} [Fintype V] [DecidableEq V]

theorem proposition_2_8_of_m_eq_one
    (rt : LeafRootedTree V) (hm : rt.m = 1) {lam : ℝ} (hlam : 1 < lam)
    (hadm : rt.IsAdmissible lam) (k : ℕ) (hk : 0 < k)
    (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ n0 : ℕ, ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (B : BipartiteHost W),
        B.IsNearRegular κ → n0 ≤ B.n → M0 ≤ (B.n : ℝ) * (B.p ^ lam) →
        HasClassPreservingCopy rt k B := by
  classical
  have hIcard : rt.I.card = 1 := by
    simpa [LeafRootedTree.m] using hm
  obtain ⟨c, hI⟩ := Finset.card_eq_one.mp hIcard
  haveI hInnerSub : Subsingleton rt.Inner := rt.inner_subsingleton hI
  set r : ℕ := rt.R.card with hr
  have hrpos : 0 < r := by
    rw [hr]
    exact Finset.card_pos.mpr rt.R_nonempty
  have hr_lam : (r : ℝ) ≤ lam := by
    have h := rt.R_card_le_of_admissible hm hI hadm
    rw [← hr] at h
    exact h
  have hκpos : (0 : ℝ) < κ := lt_of_lt_of_le zero_lt_one hκ
  have hfirst_nonneg : (0 : ℝ) ≤ 2 * (r : ℝ) * κ := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hκ0 : (0 : ℝ) ≤ κ := le_of_lt hκpos
    nlinarith [mul_nonneg hr0 hκ0]
  have hpow_nonneg : (0 : ℝ) ≤ (2 * κ) ^ (r + 1) :=
    pow_nonneg (by linarith) _
  have hsecond_nonneg : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (2 * κ) ^ (r + 1) :=
    mul_nonneg (Nat.cast_nonneg _) hpow_nonneg
  let M0 : ℝ := 2 * (r : ℝ) * κ + ((k - 1 : ℕ) : ℝ) * (2 * κ) ^ (r + 1) + 1
  have hM0_pos : 0 < M0 := by
    simp only [M0]
    nlinarith [hfirst_nonneg, hsecond_nonneg]
  have hM0_gt1 : 2 * (r : ℝ) * κ < M0 := by
    simp only [M0]
    nlinarith [hsecond_nonneg]
  have hM0_gt2 : ((k - 1 : ℕ) : ℝ) * (2 * κ) ^ (r + 1) < M0 := by
    simp only [M0]
    nlinarith [hfirst_nonneg]
  refine ⟨1, M0, hM0_pos, ?_⟩
  intro W _ _ B hNr hn hM
  have hnpos : 0 < B.n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hnpos
  have hE : 0 < ecard B.G := B.edge_pos_of_nearRegular hNr hnpos
  have hp_pos : 0 < B.p := B.p_pos hNr hnpos hE
  have hp_le_one : B.p ≤ 1 := B.p_le_one hnpos
  have hdeg := B.nearRegular_degreeBounds hNr hnpos
  let b0 : Bool := rt.colour c
  let A : Finset W := Finset.univ.filter (fun v => B.colour v = b0)
  let Rside : Finset W := Finset.univ.filter (fun v => B.colour v = !b0)
  have hclassA : (B.n : ℝ) / (2 * κ) ≤ (A.card : ℝ) := by
    have h := B.classSize_ge hNr hnpos hE b0
    simpa [A, BipartiteHost.classSize] using h
  have hd_eq : B.avgDegree = (B.n : ℝ) * B.p := by
    simp only [BipartiteHost.p]
    field_simp [ne_of_gt hnR]
  have hlam_ge_one : (1 : ℝ) ≤ lam := le_of_lt hlam
  have hp_lam_le_p : B.p ^ lam ≤ B.p := by
    have h := Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one hlam_ge_one
    simpa [Real.rpow_one] using h
  let δ : ℝ := B.avgDegree / κ
  have hM_le_avg : (B.n : ℝ) * B.p ^ lam ≤ B.avgDegree := by
    calc
      (B.n : ℝ) * B.p ^ lam ≤ (B.n : ℝ) * B.p :=
        mul_le_mul_of_nonneg_left hp_lam_le_p (le_of_lt hnR)
      _ = B.avgDegree := hd_eq.symm
  have hδ_ge_2r : 2 * (r : ℝ) ≤ δ := by
    have hd_ge : 2 * (r : ℝ) * κ < B.avgDegree :=
      lt_of_lt_of_le hM0_gt1 (le_trans hM hM_le_avg)
    rw [show δ = B.avgDegree / κ from rfl]
    rw [le_div_iff₀ hκpos]
    nlinarith
  have hδhalf_nonneg : (0 : ℝ) ≤ δ / 2 := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  let S : ℕ := ∑ a ∈ A, (tupleSet (nbrs B.G a) r).card
  have hDC : S = ∑ f : Fin r ↪ W,
      (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card := by
    unfold S
    have hL : ∀ a ∈ A, (tupleSet (nbrs B.G a) r).card =
        ∑ f : Fin r ↪ W, if (∀ i, B.G.Adj a (f i)) then 1 else 0 := by
      intro a _
      have hset : tupleSet (nbrs B.G a) r =
          Finset.univ.filter (fun f : Fin r ↪ W => ∀ i, B.G.Adj a (f i)) := by
        ext f
        simp [tupleSet, mem_nbrs]
      rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
    calc
      ∑ a ∈ A, (tupleSet (nbrs B.G a) r).card
          = ∑ a ∈ A, ∑ f : Fin r ↪ W,
              (if (∀ i, B.G.Adj a (f i)) then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            exact hL a ha
      _ = ∑ f : Fin r ↪ W, ∑ a ∈ A,
              (if (∀ i, B.G.Adj a (f i)) then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ f : Fin r ↪ W,
              (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card := by
            refine Finset.sum_congr rfl fun f _ => ?_
            exact (Finset.card_filter (fun a => ∀ i, B.G.Adj a (f i)) A).symm
  have hEach : ∀ a ∈ A, (δ / 2) ^ r ≤
      ((tupleSet (nbrs B.G a) r).card : ℝ) := by
    intro a ha
    have hdeg_ge : δ ≤ (deg B.G a : ℝ) := (hdeg a).1
    have hdeg_2r : (2 : ℝ) * (r : ℝ) ≤ (deg B.G a : ℝ) :=
      le_trans hδ_ge_2r hdeg_ge
    have hdesc : (δ / 2) ^ r ≤ ((deg B.G a).descFactorial r : ℝ) := by
      have hdeg_2r_nat : 2 * r ≤ deg B.G a := by
        exact_mod_cast hdeg_2r
      have hr_le_deg : r ≤ deg B.G a + 1 := by omega
      have hcast : ((deg B.G a + 1 - r : ℕ) : ℝ) =
          (deg B.G a : ℝ) + 1 - (r : ℝ) := by
        rw [Nat.cast_sub hr_le_deg]
        push_cast
        ring
      have hbase : δ / 2 ≤ ((deg B.G a + 1 - r : ℕ) : ℝ) := by
        rw [hcast]
        nlinarith
      have hpow : (δ / 2) ^ r ≤ (((deg B.G a + 1 - r : ℕ) : ℝ)) ^ r :=
        pow_le_pow_left₀ hδhalf_nonneg hbase r
      have hdesc2 : ((((deg B.G a + 1 - r : ℕ)) ^ r : ℕ) : ℝ) ≤
          ((deg B.G a).descFactorial r : ℝ) := by
        exact_mod_cast Nat.pow_sub_le_descFactorial (deg B.G a) r
      calc
        (δ / 2) ^ r ≤ (((deg B.G a + 1 - r : ℕ) : ℝ)) ^ r := hpow
        _ = ((((deg B.G a + 1 - r : ℕ)) ^ r : ℕ) : ℝ) := by
              push_cast
              ring
        _ ≤ ((deg B.G a).descFactorial r : ℝ) := hdesc2
    rw [card_tupleSet]
    simpa [deg] using hdesc
  have hS_lower : (A.card : ℝ) * (δ / 2) ^ r ≤ (S : ℝ) := by
    have hsum : (S : ℝ) =
        ∑ a ∈ A, ((tupleSet (nbrs B.G a) r).card : ℝ) := by
      simp [S]
    rw [hsum]
    calc
      (A.card : ℝ) * (δ / 2) ^ r = ∑ a ∈ A, (δ / 2) ^ r := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ A, ((tupleSet (nbrs B.G a) r).card : ℝ) :=
        Finset.sum_le_sum fun a ha => hEach a ha
  have hS_ge_class : ((B.n : ℝ) / (2 * κ)) * (δ / 2) ^ r ≤ (S : ℝ) := by
    have hpow : (0 : ℝ) ≤ (δ / 2) ^ r := pow_nonneg hδhalf_nonneg r
    exact le_trans (mul_le_mul_of_nonneg_right hclassA hpow) hS_lower
  have hex : ∃ f : Fin r ↪ W, f ∈ tupleSet Rside r ∧
      k ≤ (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card := by
    by_contra h
    push Not at h
    have htuple_card_le : (tupleSet Rside r).card ≤ B.n ^ r := by
      rw [card_tupleSet]
      have hRside_card : Rside.card ≤ B.n := by
        have h := B.classSize_le_n (!b0)
        have hR : (Rside.card : ℝ) ≤ (B.n : ℝ) := by
          simpa [Rside, BipartiteHost.classSize] using h
        exact_mod_cast hR
      calc
        Rside.card.descFactorial r ≤ Rside.card ^ r :=
          Nat.descFactorial_le_pow Rside.card r
        _ ≤ B.n ^ r := Nat.pow_le_pow_left hRside_card r
    have hS₂_nat : (∑ f : Fin r ↪ W,
        (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card) ≤
        (k - 1) * B.n ^ r := by
      calc
        ∑ f : Fin r ↪ W, (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card
            ≤ ∑ f : Fin r ↪ W,
                (if f ∈ tupleSet Rside r then (k - 1) else 0) := by
              refine Finset.sum_le_sum fun f _ => ?_
              by_cases hf : f ∈ tupleSet Rside r
              · have hlt := h f hf
                have hle : (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card ≤ k - 1 := by
                  omega
                simp [hf, hle]
              · have hzero : (A.filter (fun a => ∀ i, B.G.Adj a (f i))).card = 0 := by
                  rw [Finset.card_eq_zero]
                  apply Finset.filter_eq_empty_iff.mpr
                  intro a haA hadj
                  have ha_col : B.colour a = b0 := (Finset.mem_filter.mp haA).2
                  have hfR : f ∈ tupleSet Rside r := by
                    rw [mem_tupleSet]
                    intro i
                    have hne := B.proper (hadj i)
                    have hcol : B.colour (f i) = !b0 := by
                      rw [ha_col] at hne
                      cases hc : B.colour (f i) <;> cases hb : b0 <;> simp_all
                    simp [Rside, hcol]
                  exact hf hfR
                simp [hf, hzero]
        _ = (k - 1) * (tupleSet Rside r).card := by
              rw [Finset.sum_ite_mem_eq]
              simp [Finset.sum_const, Nat.mul_comm]
        _ ≤ (k - 1) * B.n ^ r :=
              Nat.mul_le_mul_left (k - 1) htuple_card_le
    have hS_upper : (S : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (B.n : ℝ) ^ r := by
      rw [hDC]
      exact_mod_cast hS₂_nat
    have hp_lam_le_pr : B.p ^ lam ≤ B.p ^ r := by
      have h := Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one hr_lam
      simpa [Real.rpow_natCast] using h
    have hbig : ((k - 1 : ℕ) : ℝ) * (2 * κ) ^ (r + 1) < (B.n : ℝ) * B.p ^ r := by
      calc
        ((k - 1 : ℕ) : ℝ) * (2 * κ) ^ (r + 1) < M0 := hM0_gt2
        _ ≤ (B.n : ℝ) * B.p ^ lam := hM
        _ ≤ (B.n : ℝ) * B.p ^ r :=
          mul_le_mul_of_nonneg_left hp_lam_le_pr (le_of_lt hnR)
    have hT_eq : ((B.n : ℝ) / (2 * κ)) * (δ / 2) ^ r =
        ((B.n : ℝ) ^ (r + 1) * B.p ^ r) / (2 * κ) ^ (r + 1) := by
      have hδhalf : δ / 2 = (B.n : ℝ) * B.p / (2 * κ) := by
        simp only [δ]
        rw [hd_eq]
        field_simp
      rw [hδhalf, div_pow, mul_pow]
      rw [show (2 * κ) ^ (r + 1) = (2 * κ) * (2 * κ) ^ r by rw [pow_succ']]
      rw [show (B.n : ℝ) ^ (r + 1) = (B.n : ℝ) * (B.n : ℝ) ^ r by rw [pow_succ']]
      field_simp
    have htarget_lt : ((k - 1 : ℕ) : ℝ) * (B.n : ℝ) ^ r <
        ((B.n : ℝ) / (2 * κ)) * (δ / 2) ^ r := by
      rw [hT_eq, lt_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < 2 * κ) (r + 1))]
      have hbig' := mul_lt_mul_of_pos_right hbig (pow_pos hnR r)
      calc
        ((k - 1 : ℕ) : ℝ) * (B.n : ℝ) ^ r * (2 * κ) ^ (r + 1)
            = ((k - 1 : ℕ) : ℝ) * (2 * κ) ^ (r + 1) * (B.n : ℝ) ^ r := by ring
        _ < (B.n : ℝ) * B.p ^ r * (B.n : ℝ) ^ r := hbig'
        _ = (B.n : ℝ) ^ (r + 1) * B.p ^ r := by
              rw [show (B.n : ℝ) ^ (r + 1) = (B.n : ℝ) * (B.n : ℝ) ^ r by
                rw [pow_succ']]
              ring
    have hcontra : ((k - 1 : ℕ) : ℝ) * (B.n : ℝ) ^ r < (S : ℝ) :=
      lt_of_lt_of_le htarget_lt hS_ge_class
    linarith
  obtain ⟨f, hf, hcommon⟩ := hex
  let C : Finset W := A.filter (fun a => ∀ i, B.G.Adj a (f i))
  have hCcard : k ≤ C.card := by simpa [C] using hcommon
  have hCcardF : k ≤ Fintype.card C := by
    rw [Fintype.card_coe]
    exact hCcard
  let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let centers : Fin k → W := fun i => (eC.symm (Fin.castLE hCcardF i)).1
  have hcenters_inj : Function.Injective centers := by
    intro i j hij
    have h1 : eC.symm (Fin.castLE hCcardF i) = eC.symm (Fin.castLE hCcardF j) :=
      Subtype.ext hij
    have h2 : Fin.castLE hCcardF i = Fin.castLE hCcardF j :=
      eC.symm.injective h1
    exact Fin.castLE_injective hCcardF h2
  have hcenters_memC : ∀ i, centers i ∈ C := by
    intro i
    exact (eC.symm (Fin.castLE hCcardF i)).2
  have hcenters_memA : ∀ i, centers i ∈ A := by
    intro i
    exact (Finset.mem_filter.mp (hcenters_memC i)).1
  have hcenters_adj : ∀ i j, B.G.Adj (centers i) (f j) := by
    intro i j
    exact (Finset.mem_filter.mp (hcenters_memC i)).2 j
  have hfR : ∀ i, f i ∈ Rside := mem_tupleSet.mp hf
  have hf_col : ∀ i, B.colour (f i) = !b0 := by
    intro i
    exact (Finset.mem_filter.mp (hfR i)).2
  have hcenters_col : ∀ i, B.colour (centers i) = b0 := by
    intro i
    exact (Finset.mem_filter.mp (hcenters_memA i)).2
  have hcardRoot : Fintype.card rt.Root = r := by
    unfold LeafRootedTree.Root
    rw [Fintype.card_coe]
  let eR : rt.Root ≃ Fin r := Fintype.equivFinOfCardEq hcardRoot
  have hroot_col : ∀ ρ : rt.Root, rt.colour ρ.1 = !b0 := by
    intro ρ
    have hadj : rt.G.Adj ρ.1 c := rt.root_adj_center hI ρ.2
    have hne : rt.colour ρ.1 ≠ rt.colour c := rt.colour_proper hadj
    cases hp : rt.colour ρ.1 <;> cases hc : rt.colour c <;> simp_all [b0]
  let φ : rt.BlowupVertex k → W := fun x =>
    match x with
    | Sum.inl ρ => f (eR ρ)
    | Sum.inr q => centers q.1
  have hφinj : Function.Injective φ := by
    intro x y hxy
    rcases x with ρ | ⟨i, ix⟩ <;> rcases y with σ | ⟨j, jy⟩
    · have h1 : eR ρ = eR σ := f.injective hxy
      have h2 : ρ = σ := eR.injective h1
      rw [h2]
    · have hcol1 : B.colour (f (eR ρ)) = !b0 := hf_col (eR ρ)
      have hcol2 : B.colour (centers j) = b0 := hcenters_col j
      have hcol_eq : B.colour (f (eR ρ)) = B.colour (centers j) :=
        congrArg B.colour hxy
      rw [hcol1, hcol2] at hcol_eq
      cases hb : b0 <;> simp [hb] at hcol_eq
    · have hcol1 : B.colour (centers i) = b0 := hcenters_col i
      have hcol2 : B.colour (f (eR σ)) = !b0 := hf_col (eR σ)
      have hcol_eq : B.colour (centers i) = B.colour (f (eR σ)) :=
        congrArg B.colour hxy
      rw [hcol1, hcol2] at hcol_eq
      cases hb : b0 <;> simp [hb] at hcol_eq
    · have hij : i = j := hcenters_inj hxy
      subst hij
      rw [Subsingleton.elim ix jy]
  have hφhom : ∀ {x y : rt.BlowupVertex k},
      (rt.blowup k).Adj x y → B.G.Adj (φ x) (φ y) := by
    intro x y hxy
    rcases x with ρ | ⟨i, ix⟩ <;> rcases y with σ | ⟨j, jy⟩
    · exact hxy.elim
    · exact (hcenters_adj j (eR ρ)).symm
    · exact hcenters_adj i (eR σ)
    · have hix : ix.1 = c := rt.eq_center_of_mem_I hI ix.2
      have hjy : jy.1 = c := rt.eq_center_of_mem_I hI jy.2
      have hadj : rt.G.Adj ix.1 jy.1 := hxy.2
      rw [hix, hjy] at hadj
      exfalso
      exact rt.G.loopless.irrefl (a := c) hadj
  have hφcol : ∀ x : rt.BlowupVertex k,
      B.colour (φ x) = rt.blowupColour k x := by
    intro x
    rcases x with ρ | ⟨i, ix⟩
    · have h1 : B.colour (f (eR ρ)) = !b0 := hf_col (eR ρ)
      have h2 : rt.colour ρ.1 = !b0 := hroot_col ρ
      simp only [φ, LeafRootedTree.blowupColour]
      rw [h1, h2]
    · have hinner : ix.1 = c := rt.eq_center_of_mem_I hI ix.2
      have h1 : B.colour (centers i) = b0 := hcenters_col i
      have h2 : rt.colour ix.1 = b0 := by
        rw [hinner]
      simp only [φ, LeafRootedTree.blowupColour]
      rw [h1, h2]
  exact ⟨φ, hφinj, hφhom, hφcol⟩

end MainTheorem

end LeafCondition
