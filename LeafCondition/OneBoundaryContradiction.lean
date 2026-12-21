import LeafCondition.Registration
import LeafCondition.OneBoundary

/-!
# Abstract one-boundary registration contradiction

This file packages the registration construction and contradiction lemmas into
the combinatorial core of Lemma 3.2: if a maximal good registration has many
unregistered edges, and the induction hypothesis for the smaller tree is
available, then we obtain a contradiction.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u v

variable {V' : Type v} [Fintype V'] [DecidableEq V']
variable {W : Type u} [Fintype W] [DecidableEq W]

namespace LeafRootedTree

variable (st : LeafRootedTree V')

/-- The combinatorial one-boundary contradiction: a maximal good registration
for the smaller tree, with many unregistered edges and the induction hypothesis
for the smaller tree, yields `False`. -/
lemma oneBoundary_registration_contradiction
    (B : BipartiteHost W) (K : ℕ) (rstar : st.Root) (y : st.Inner) (ε : ℝ)
    (G : Finset (st.BlowupVertex K → W)) (L : ℕ)
    {κ γ C c_e c_nr lam : ℝ}
    (hK : 0 < K) (hyadj : st.G.Adj rstar.1 y.1)
    (hgood : st.IsMaximalGood B K rstar y ε G)
    (hNr : B.IsNearRegular κ) (hn : 0 < B.n)
    (hε : 0 < ε) (hd : 2 * (K : ℝ) ≤ ε * B.avgDegree)
    (hγ : 0 < γ) (hLpos : 0 < L)
    (hCdef : C = 2 * κ * (K : ℝ) * (st.R.card : ℝ) / ε)
    (hC : C ≤ γ * B.avgDegree / 4)
    (hL : 8 * C * κ / γ ≤ (L : ℝ))
    (hunreg : γ * (B.n : ℝ) * B.avgDegree ≤
      (st.unregisteredEdges B K rstar y G).card)
    (hc_e_def : c_e = γ / (2 * (2 : ℝ) ^ (2 * L + 2)))
    (hc_e : 0 < c_e) (hc_nr : 0 < c_nr)
    (r : ℕ)
    (hr_nr : c_nr * B.avgDegree / 2 ≤ (r : ℝ))
    (hr_edge : (r : ℝ) ≤ c_e * B.avgDegree / 2)
    (hlam : 1 < lam)
    {n0' : ℕ} {M0' : ℝ}
    (hord : (n0' : ℝ) ≤ c_e * (B.n : ℝ) / κ)
    (hdens : M0' ≤ (c_nr / 2) ^ lam * ((B.n : ℝ) * B.p ^ lam))
    (hind : ∀ (W' : Type u) [Fintype W'] [DecidableEq W'],
      ∀ (B' : BipartiteHost W'),
        B'.IsNearRegular (2 * κ / c_nr) → n0' ≤ B'.n →
        M0' ≤ (B'.n : ℝ) * B'.p ^ lam → HasClassPreservingCopy st K B') :
    False := by
  classical
  obtain ⟨S, Eret, hEret_sub, hSind, hEret_vert, T, hBpr_nr, hcard_lb, hpow_lb⟩ :=
    st.registration_construction B K rstar y ε G L hK hyadj hgood hNr hn hε hd
      hγ hLpos hCdef hC hL hunreg hc_e_def hc_e hc_nr r hr_nr hr_edge hlam
  let Bpr := prunedHost (st.retainedHost B K rstar y ε G L S Eret hEret_sub) T
  have hBpr_nr' : Bpr.IsNearRegular (2 * κ / c_nr) := by
    simpa [Bpr] using hBpr_nr
  have hBpr_ord : n0' ≤ Bpr.n := by
    have hR : (n0' : ℝ) ≤ (Bpr.n : ℝ) := le_trans hord hcard_lb
    exact_mod_cast hR
  have hBpr_dens : M0' ≤ (Bpr.n : ℝ) * Bpr.p ^ lam := le_trans hdens hpow_lb
  have hBpr_copy : HasClassPreservingCopy st K Bpr :=
    hind _ Bpr hBpr_nr' hBpr_ord hBpr_dens
  exact st.registration_contradiction_from_copy_condition B K rstar y ε G L
    hK hyadj hgood S Eret hEret_sub hSind hEret_vert T hBpr_nr hcard_lb hpow_lb
    (by rfl) hord hdens
    (fun _ _ _ => hBpr_copy)

end LeafRootedTree

end LeafCondition
