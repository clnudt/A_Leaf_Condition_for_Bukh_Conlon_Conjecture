import LeafCondition.TreeAtom
import LeafCondition.TreeCounts

set_option maxHeartbeats 800000

/-!
# The initial prediction bound of Lemma 2.5

For a random tree homomorphism from a leaf-rooted tree `T` into a
`κ`-near-regular bipartite host `G`, a prediction `g` of the values on the
non-root vertices from the values on the roots is correct with probability at
most
`2 κ^{v(T)} / (n^{m(T)} p(T)^{e(T)})`,
and consequently at most
`2 κ^{v(T)} (n p(T)^λ)^{-m(T)}`
whenever `e(T) ≤ λ m(T)`.

The proof combines the pointwise atom bound of Lemma 2.4(v) with the
observation that on the prediction event the restriction to the roots
determines the whole map.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

lemma BipartiteHost.avgDegree_eq_n_mul_p (B : BipartiteHost U) (hn : 0 < B.n) :
    B.avgDegree = (B.n : ℝ) * B.p := by
  have hnR : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  unfold BipartiteHost.p
  field_simp [ne_of_gt hnR]

/-- The event that a map `f : V → U` agrees with the prediction `g` on the
non-root vertices. -/
noncomputable def predictionEvent (rt : LeafRootedTree V)
    (g : (↥rt.R → U) → (↥rt.I → U)) : Finset (V → U) := by
  classical
  exact Finset.univ.filter (fun f : V → U =>
    (fun i : ↥rt.I => f i.1) = g (fun r : ↥rt.R => f r.1))

@[simp] lemma mem_predictionEvent (rt : LeafRootedTree V)
    (g : (↥rt.R → U) → (↥rt.I → U)) (f : V → U) :
    f ∈ predictionEvent rt g ↔
      (fun i : ↥rt.I => f i.1) = g (fun r : ↥rt.R => f r.1) := by
  classical
  simp [predictionEvent]

/-- On the prediction event, the restriction to the roots determines the whole
map, so the event has at most `|U|^{|R|}` elements. -/
lemma predictionEvent_card_le (rt : LeafRootedTree V)
    (g : (↥rt.R → U) → (↥rt.I → U)) :
    (predictionEvent rt g).card ≤ (Fintype.card U) ^ rt.R.card := by
  classical
  let E := predictionEvent rt g
  let res : (V → U) → (↥rt.R → U) := fun f r => f r.1
  have hmaps : Set.MapsTo res (E : Set (V → U))
      (Finset.univ : Finset (↥rt.R → U)) := by
    intro f _
    simp
  have hinj : Set.InjOn res (E : Set (V → U)) := by
    intro f hf f' hf' hrest
    have hfE : f ∈ E := hf
    have hf'E : f' ∈ E := hf'
    rw [mem_predictionEvent] at hfE hf'E
    funext v
    by_cases hv : v ∈ rt.R
    · have hv' := congrFun hrest ⟨v, hv⟩
      simpa using hv'
    · have hvi : v ∈ rt.I := by rw [LeafRootedTree.mem_I]; exact hv
      have h1 := congrFun hfE ⟨v, hvi⟩
      have h2 := congrFun hf'E ⟨v, hvi⟩
      have hrg : (fun r : ↥rt.R => f r.1) = (fun r : ↥rt.R => f' r.1) := hrest
      rw [hrg] at h1
      exact h1.trans h2.symm
  have hcard := Finset.card_le_card_of_injOn res hmaps hinj
  calc
    E.card ≤ Fintype.card (↥rt.R → U) := by simpa using hcard
    _ = (Fintype.card U) ^ (Fintype.card ↥rt.R) := Fintype.card_fun
    _ = (Fintype.card U) ^ rt.R.card := by rw [Fintype.card_coe]

/-- Algebraic simplification of the product of the event-cardinality bound and
the pointwise atom bound. -/
lemma card_mul_atomBound_eq (rt : LeafRootedTree V) (B : BipartiteHost U) {κ : ℝ}
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n) :
    (B.n : ℝ) ^ (rt.R.card : ℝ) *
        (2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
          ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card V : ℝ) - 1)))
      = 2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
          ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hPpos : 0 < B.p := B.p_pos hNr hn hE
  have hd_eq : B.avgDegree = (B.n : ℝ) * B.p := B.avgDegree_eq_n_mul_p hn
  have hℓe : (Fintype.card V : ℝ) = (rt.eT : ℝ) + 1 := by
    have h := rt.eT_succ_card
    have h' : ((rt.eT + 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h
    simpa using h'.symm
  have hℓm : (Fintype.card V : ℝ) = (rt.m : ℝ) + (rt.R.card : ℝ) := by
    have h := rt.card_R_add_m
    have h' : ((rt.R.card : ℝ) + (rt.m : ℝ)) = (Fintype.card V : ℝ) := by
      exact_mod_cast h
    rw [← h']
    exact add_comm _ _
  have he_eq : (rt.eT : ℝ) + 1 = (rt.m : ℝ) + (rt.R.card : ℝ) := by
    linarith
  have hN1 : (B.n : ℝ) * (B.n : ℝ) ^ (rt.eT : ℝ) =
      (B.n : ℝ) ^ (rt.m : ℝ) * (B.n : ℝ) ^ (rt.R.card : ℝ) := by
    calc
      (B.n : ℝ) * (B.n : ℝ) ^ (rt.eT : ℝ)
          = (B.n : ℝ) ^ ((rt.eT : ℝ) + 1) := by
              rw [Real.rpow_add hNpos, Real.rpow_one]
              ring
      _ = (B.n : ℝ) ^ ((rt.m : ℝ) + (rt.R.card : ℝ)) := by rw [he_eq]
      _ = (B.n : ℝ) ^ (rt.m : ℝ) * (B.n : ℝ) ^ (rt.R.card : ℝ) :=
              Real.rpow_add hNpos _ _
  have hden : (B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card V : ℝ) - 1)
      = ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) *
          (B.n : ℝ) ^ (rt.R.card : ℝ) := by
    have hexp : (Fintype.card V : ℝ) - 1 = (rt.eT : ℝ) := by linarith
    rw [hexp, hd_eq, Real.mul_rpow (le_of_lt hNpos) (le_of_lt hPpos)]
    rw [← mul_assoc, hN1]
    ring
  have hDpos : 0 < (B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hPpos _)
  have hRne : (B.n : ℝ) ^ (rt.R.card : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hNpos _).ne'
  rw [hden]
  field_simp [hRne, hDpos.ne']

/-- The first bound of Lemma 2.5. -/
theorem prob_predictionEvent_le (rt : LeafRootedTree V) (B : BipartiteHost U)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (hcard : 2 ≤ Fintype.card V)
    (g : (↥rt.R → U) → (↥rt.I → U)) :
    (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B
        (B.deg_pos_of_nearRegular hNr) (B.edge_pos_of_nearRegular hNr hn)).prob
      (predictionEvent rt g) ≤
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) := by
  classical
  let μ := treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B
    (B.deg_pos_of_nearRegular hNr) (B.edge_pos_of_nearRegular hNr hn)
  let E := predictionEvent rt g
  let C : ℝ := 2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
    ((B.n : ℝ) * (B.avgDegree : ℝ) ^ ((Fintype.card V : ℝ) - 1))
  have hpoint : ∀ f ∈ E, μ.mass f ≤ C := by
    intro f _
    dsimp [μ, C]
    exact treeHomLaw_mass_le rt.G rt.isTree rt.colour rt.colour_proper B
      hNr hn hcard hκ1 f
  have hsum : μ.prob E ≤ (E.card : ℝ) * C := by
    rw [FinProb.prob]
    calc
      (∑ f ∈ E, μ.mass f) ≤ ∑ f ∈ E, C := Finset.sum_le_sum hpoint
      _ = (E.card : ℝ) * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hEcard : (E.card : ℝ) ≤ (B.n : ℝ) ^ (rt.R.card : ℝ) := by
    have hnat : E.card ≤ B.n ^ rt.R.card := by
      simpa [E, BipartiteHost.n] using predictionEvent_card_le rt g
    have hcast : (E.card : ℝ) ≤ ((B.n ^ rt.R.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_pow] using hcast
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hdpos : 0 < B.avgDegree := B.avgDegree_pos hn hE
  have hκnonneg : 0 ≤ κ := by linarith
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hκnonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hdpos) _))
  have hbound : μ.prob E ≤ (B.n : ℝ) ^ (rt.R.card : ℝ) * C := by
    calc
      μ.prob E ≤ (E.card : ℝ) * C := hsum
      _ ≤ (B.n : ℝ) ^ (rt.R.card : ℝ) * C :=
            mul_le_mul_of_nonneg_right hEcard hCnonneg
  exact hbound.trans_eq (card_mul_atomBound_eq rt B hNr hn)

/-- If `e(T) ≤ λ m(T)`, the first prediction bound can be written using the
exponent `λ`. -/
lemma atomBound_le_lambda (rt : LeafRootedTree V) (B : BipartiteHost U) {κ lam : ℝ}
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hlam : (rt.eT : ℝ) ≤ lam * (rt.m : ℝ)) :
    2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) ≤
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) *
        ((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (-(rt.m : ℝ)) := by
  classical
  have hκpos : 0 < κ := hNr.1
  have hNpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have hE := B.edge_pos_of_nearRegular hNr hn
  have hPpos : 0 < B.p := B.p_pos hNr hn hE
  have hPle : B.p ≤ 1 := B.p_le_one hn
  have hApos : 0 < 2 * (κ : ℝ) ^ (Fintype.card V : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hκpos _)
  have hpowle : (B.p : ℝ) ^ (lam * (rt.m : ℝ)) ≤ (B.p : ℝ) ^ (rt.eT : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hPpos hPle hlam
  have hden_le : (B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ)) ≤
      (B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ) :=
    mul_le_mul_of_nonneg_left hpowle (Real.rpow_nonneg (le_of_lt hNpos) _)
  have hden_pos : 0 < (B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hPpos _)
  have hrec : 1 / ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) ≤
      1 / ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ))) :=
    one_div_le_one_div_of_le hden_pos hden_le
  have hbase_pos : 0 < (B.n : ℝ) * (B.p : ℝ) ^ lam :=
    mul_pos hNpos (Real.rpow_pos_of_pos hPpos _)
  have hPpow : ((B.p : ℝ) ^ lam) ^ (rt.m : ℕ) =
      (B.p : ℝ) ^ (lam * (rt.m : ℝ)) := by
    rw [← Real.rpow_natCast ((B.p : ℝ) ^ lam) rt.m]
    exact (Real.rpow_mul (le_of_lt hPpos) lam (rt.m : ℝ)).symm
  have hneg : ((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (-(rt.m : ℝ)) =
      1 / ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ))) := by
    calc
      ((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (-(rt.m : ℝ))
          = (((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (rt.m : ℝ))⁻¹ := by
              rw [Real.rpow_neg (le_of_lt hbase_pos)]
      _ = (((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (rt.m : ℕ))⁻¹ := by
              rw [Real.rpow_natCast]
      _ = ((B.n : ℝ) ^ (rt.m : ℕ) * ((B.p : ℝ) ^ lam) ^ (rt.m : ℕ))⁻¹ := by
              rw [mul_pow]
      _ = ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ)))⁻¹ := by
              rw [hPpow, ← Real.rpow_natCast (B.n : ℝ) rt.m]
      _ = 1 / ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ))) := by
              rw [one_div]
  calc
    2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ))
        = (2 * (κ : ℝ) ^ (Fintype.card V : ℝ)) *
            (1 / ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ))) := by
              rw [mul_one_div]
    _ ≤ (2 * (κ : ℝ) ^ (Fintype.card V : ℝ)) *
            (1 / ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (lam * (rt.m : ℝ)))) :=
              mul_le_mul_of_nonneg_left hrec (le_of_lt hApos)
    _ = 2 * (κ : ℝ) ^ (Fintype.card V : ℝ) *
            ((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (-(rt.m : ℝ)) := by
              rw [hneg]

/-- The second bound of Lemma 2.5. -/
theorem prob_predictionEvent_le_lambda (rt : LeafRootedTree V)
    (B : BipartiteHost U) {κ lam : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hκ1 : 1 ≤ κ) (hlam : (rt.eT : ℝ) ≤ lam * (rt.m : ℝ))
    (hcard : 2 ≤ Fintype.card V)
    (g : (↥rt.R → U) → (↥rt.I → U)) :
    (treeHomLaw rt.G rt.isTree rt.colour rt.colour_proper B
        (B.deg_pos_of_nearRegular hNr) (B.edge_pos_of_nearRegular hNr hn)).prob
      (predictionEvent rt g) ≤
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) *
        ((B.n : ℝ) * (B.p : ℝ) ^ lam) ^ (-(rt.m : ℝ)) :=
  (prob_predictionEvent_le rt B hNr hn hκ1 hcard g).trans
    (atomBound_le_lambda rt B hNr hn hlam)

end LeafCondition
