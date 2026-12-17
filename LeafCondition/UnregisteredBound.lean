import LeafCondition.Counterexample
import LeafCondition.OneBoundaryContradiction

/-!
# The `o(nd)` unregistered-edge bound

Using the abstract one-boundary registration contradiction, this file proves
that in a counterexample sequence, for fixed local parameters, a maximal good
registration of the one-boundary smaller tree has only `o(nd)` unregistered
edges.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

/-- The embedding proposition for a (smaller) rooted tree, stated for all hosts
in a fixed universe `u`. -/
def EmbeddingProposition (rt : LeafRootedTree V) (k : ℕ) (κ lam : ℝ) : Prop :=
  ∃ n0 : ℕ, ∃ M0 : ℝ, 0 < M0 ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] (B : BipartiteHost W),
      B.IsNearRegular κ → n0 ≤ B.n → M0 ≤ (B.n : ℝ) * (B.p ^ lam) →
      HasClassPreservingCopy rt k B

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The `o(nd)` unregistered-edge bound in a counterexample sequence for a
component `U` with a single boundary vertex. -/
theorem unregistered_edges_eventually_lt
    {k : ℕ} {κ lam : ℝ} (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 1 ≤ κ) (hadm : rt.IsAdmissible lam)
    (D U : Finset V) (hU : U ∈ rt.components D)
    (hbound : (rt.Bset U).card = 1)
    (hind : ∀ (V' : Type v) [Fintype V'] [DecidableEq V']
      (st : LeafRootedTree V'), st.m < rt.m → st.IsAdmissible lam →
      ∀ (K : ℕ), 0 < K → ∀ (κ' : ℝ), 1 ≤ κ' →
        EmbeddingProposition.{u, v} st K κ' lam)
    (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) (γ : ℝ) (hγ : 0 < γ) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ G : Finset ((rt.oneBoundarySmallTree hbound hadm).BlowupVertex K →
          S.W n),
        (rt.oneBoundarySmallTree hbound hadm).IsMaximalGood (S.B n) K
          (rt.oneBoundaryReferenceRoot hbound hadm)
          (rt.oneBoundaryInner hbound hadm) ε G →
        ((rt.oneBoundarySmallTree hbound hadm).unregisteredEdges (S.B n) K
          (rt.oneBoundaryReferenceRoot hbound hadm)
          (rt.oneBoundaryInner hbound hadm) G).card <
          γ * (S.B n).n * (S.B n).avgDegree := by
  classical
  let st := rt.oneBoundarySmallTree hbound hadm
  let rstar := rt.oneBoundaryReferenceRoot hbound hadm
  let y := rt.oneBoundaryInner hbound hadm
  have hyadj : st.G.Adj rstar.1 y.1 :=
    rt.oneBoundaryReferenceRoot_adj hbound hadm
  have hst_m : st.m < rt.m :=
    rt.oneBoundarySmallTree_m_lt hU hbound hadm
  have hst_adm : st.IsAdmissible lam :=
    rt.oneBoundarySmallTree_isAdmissible hbound hadm
  let C : ℝ := 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε
  let L : ℕ := max 1 (Nat.ceil (8 * C * κ / γ))
  have hLpos : 0 < L := by
    dsimp only [L]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL : 8 * C * κ / γ ≤ (L : ℝ) := by
    dsimp only [L]
    have hceil : 8 * C * κ / γ ≤ (Nat.ceil (8 * C * κ / γ) : ℝ) :=
      Nat.le_ceil _
    have hle_nat : Nat.ceil (8 * C * κ / γ) ≤
        max 1 (Nat.ceil (8 * C * κ / γ)) := le_max_right _ _
    have hle : (Nat.ceil (8 * C * κ / γ) : ℝ) ≤
        ((max 1 (Nat.ceil (8 * C * κ / γ)) : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    exact le_trans hceil hle
  let c_e : ℝ := γ / (2 * (2 : ℝ) ^ (2 * L + 2))
  have hc_e : 0 < c_e := by
    dsimp only [c_e]
    positivity
  let c_nr : ℝ := min (c_e / 2) 1
  have hc_nr : 0 < c_nr := by
    dsimp only [c_nr]
    exact lt_min (by positivity) zero_lt_one
  have hc_nr_le : c_nr ≤ c_e / 2 := by
    dsimp only [c_nr]
    exact min_le_left _ _
  have hc_nr_le_one : c_nr ≤ 1 := by
    dsimp only [c_nr]
    exact min_le_right _ _
  let κ' : ℝ := 2 * κ / c_nr
  have hκ' : 1 ≤ κ' := by
    dsimp only [κ']
    rw [one_le_div₀ hc_nr]
    nlinarith
  have hprop : EmbeddingProposition.{u, v} st K κ' lam :=
    hind (rt.smallVertex (rt.I \ U)) st hst_m hst_adm K hK κ' hκ'
  rcases hprop with ⟨n0', M0', _hM0'pos, hhind⟩
  have hhind' : ∀ (W' : Type u) [Fintype W'] [DecidableEq W']
      (B' : BipartiteHost W'),
      B'.IsNearRegular (2 * κ / c_nr) → n0' ≤ B'.n →
      M0' ≤ (B'.n : ℝ) * B'.p ^ lam → HasClassPreservingCopy st K B' := by
    simpa only [κ'] using hhind
  have h_eventually : ∀ᶠ n : ℕ in Filter.atTop,
      (4 * C / γ : ℝ) ≤ (n : ℝ) ∧
      (2 * (K : ℝ) / ε : ℝ) ≤ (n : ℝ) ∧
      (κ * (n0' : ℝ) / c_e : ℝ) ≤ (n : ℝ) ∧
      (M0' / (c_nr / 2) ^ lam : ℝ) ≤ (n : ℝ) ∧
      (4 / c_e : ℝ) ≤ (n : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, (4 * C / γ : ℝ) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C / γ)
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, (2 * (K : ℝ) / ε : ℝ) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (K : ℝ) / ε)
    have h3 : ∀ᶠ n : ℕ in Filter.atTop,
        (κ * (n0' : ℝ) / c_e : ℝ) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (κ * (n0' : ℝ) / c_e)
    have h4 : ∀ᶠ n : ℕ in Filter.atTop,
        (M0' / (c_nr / 2) ^ lam : ℝ) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (M0' / (c_nr / 2) ^ lam)
    have h5 : ∀ᶠ n : ℕ in Filter.atTop, (4 / c_e : ℝ) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / c_e)
    exact h1.and (h2.and (h3.and (h4.and h5)))
  rw [Filter.eventually_atTop] at h_eventually
  obtain ⟨n0, hn0⟩ := h_eventually
  refine ⟨n0, ?_⟩
  intro n hn G hG
  have h4C : (4 * C / γ : ℝ) ≤ (n : ℝ) := (hn0 n hn).1
  have h2K : (2 * (K : ℝ) / ε : ℝ) ≤ (n : ℝ) := (hn0 n hn).2.1
  have hκn0 : (κ * (n0' : ℝ) / c_e : ℝ) ≤ (n : ℝ) := (hn0 n hn).2.2.1
  have hM0 : (M0' / (c_nr / 2) ^ lam : ℝ) ≤ (n : ℝ) := (hn0 n hn).2.2.2.1
  have h4c : (4 / c_e : ℝ) ≤ (n : ℝ) := (hn0 n hn).2.2.2.2
  have hd_ge : (n : ℝ) + 1 ≤ (S.B n).avgDegree := S.avgDegree_ge hlam n
  have hd_ge_n : (n : ℝ) ≤ (S.B n).avgDegree := by linarith
  have hN_ge : (n : ℝ) + 1 ≤ (S.B n).n := by exact_mod_cast S.n_ge n
  have hN_ge_n : (n : ℝ) ≤ (S.B n).n := by linarith
  have hP_ge : (n : ℝ) + 1 ≤ (S.B n).n * ((S.B n).p ^ lam) := S.p_lam n
  have hP_ge_n : (n : ℝ) ≤ (S.B n).n * ((S.B n).p ^ lam) := by linarith
  have hdpos : 0 < (S.B n).avgDegree := by linarith
  have hC : C ≤ γ * (S.B n).avgDegree / 4 := by
    have h1 : 4 * C ≤ γ * (n : ℝ) := by
      have := (div_le_iff₀ hγ).mp h4C
      linarith
    have h2 : γ * (n : ℝ) ≤ γ * (S.B n).avgDegree :=
      mul_le_mul_of_nonneg_left hd_ge_n (le_of_lt hγ)
    have h3 : 4 * C ≤ γ * (S.B n).avgDegree := le_trans h1 h2
    linarith
  have hd : 2 * (K : ℝ) ≤ ε * (S.B n).avgDegree := by
    have h1 : 2 * (K : ℝ) ≤ ε * (n : ℝ) := by
      have := (div_le_iff₀ hε).mp h2K
      linarith
    have h2 : ε * (n : ℝ) ≤ ε * (S.B n).avgDegree :=
      mul_le_mul_of_nonneg_left hd_ge_n (le_of_lt hε)
    exact le_trans h1 h2
  have hord : (n0' : ℝ) ≤ c_e * (S.B n).n / κ := by
    have h1 : κ * (n0' : ℝ) ≤ c_e * (n : ℝ) := by
      have := (div_le_iff₀ hc_e).mp hκn0
      linarith
    have h2 : c_e * (n : ℝ) ≤ c_e * (S.B n).n :=
      mul_le_mul_of_nonneg_left hN_ge_n (le_of_lt hc_e)
    have h3 : κ * (n0' : ℝ) ≤ c_e * (S.B n).n := le_trans h1 h2
    have hκpos : 0 < κ := by linarith
    rw [le_div_iff₀ hκpos]
    nlinarith
  have hdens : M0' ≤ (c_nr / 2) ^ lam * ((S.B n).n * ((S.B n).p ^ lam)) := by
    have hbase_pos : 0 < c_nr / 2 := by positivity
    have hpow_pos : 0 < (c_nr / 2) ^ lam := Real.rpow_pos_of_pos hbase_pos lam
    have h1 : M0' ≤ (n : ℝ) * (c_nr / 2) ^ lam := by
      have := (div_le_iff₀ hpow_pos).mp hM0
      linarith
    have h3 : M0' ≤ (c_nr / 2) ^ lam * (n : ℝ) := by
      simpa [mul_comm] using h1
    have h2 : (c_nr / 2) ^ lam * (n : ℝ) ≤
        (c_nr / 2) ^ lam * ((S.B n).n * ((S.B n).p ^ lam)) :=
      mul_le_mul_of_nonneg_left hP_ge_n (le_of_lt hpow_pos)
    exact le_trans h3 h2
  let r : ℕ := Nat.ceil (c_nr * (S.B n).avgDegree / 2)
  have hr_nr : c_nr * (S.B n).avgDegree / 2 ≤ (r : ℝ) := by
    dsimp only [r]
    exact Nat.le_ceil _
  have hr_edge : (r : ℝ) ≤ c_e * (S.B n).avgDegree / 2 := by
    have hx_nonneg : 0 ≤ c_nr * (S.B n).avgDegree / 2 := by positivity
    have hr_lt : (r : ℝ) < c_nr * (S.B n).avgDegree / 2 + 1 := by
      dsimp only [r]
      exact Nat.ceil_lt_add_one hx_nonneg
    have hcnr_le' : c_nr * (S.B n).avgDegree / 2 ≤
        c_e * (S.B n).avgDegree / 4 := by
      have h1 : c_nr * (S.B n).avgDegree ≤
          (c_e / 2) * (S.B n).avgDegree :=
        mul_le_mul_of_nonneg_right hc_nr_le (le_of_lt hdpos)
      have h2 : c_nr * (S.B n).avgDegree / 2 ≤
          (c_e / 2) * (S.B n).avgDegree / 2 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
      have h3 : (c_e / 2) * (S.B n).avgDegree / 2 =
          c_e * (S.B n).avgDegree / 4 := by ring
      linarith
    have hone : (1 : ℝ) ≤ c_e * (S.B n).avgDegree / 4 := by
      have h1 : 4 / c_e ≤ (S.B n).avgDegree := le_trans h4c hd_ge_n
      have h2 : 4 ≤ c_e * (S.B n).avgDegree := by
        have := (div_le_iff₀ hc_e).mp h1
        linarith
      linarith
    linarith
  by_contra hnot
  have hunreg : γ * (S.B n).n * (S.B n).avgDegree ≤
      (st.unregisteredEdges (S.B n) K rstar y G).card := le_of_not_gt hnot
  exact st.oneBoundary_registration_contradiction (S.B n) K rstar y ε G L
    hK hyadj hG (S.nearRegular n) (S.hnAt n) hε hd hγ hLpos (by rfl) hC hL
    hunreg (by rfl) hc_e hc_nr r hr_nr hr_edge hlam hord hdens hhind'

end LeafRootedTree

end LeafCondition
