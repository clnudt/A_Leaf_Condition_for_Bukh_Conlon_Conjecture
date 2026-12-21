import LeafCondition.PhaseResampling
import LeafCondition.PhaseFactorization
import Mathlib

/-!
# Ordering and marginal losses

The measure-theoretic parts of Lemma 3.6, items (iii) and (iv).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

lemma ordering_loss_condZ
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ : ℝ)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    {ε : ℝ} (hε : 0 < ε) :
    (rt.condZLaw B hpos hE D K hU yI f b hF).prob
      ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
        (fun z => (rt.condZLaw B hpos hE D K hU yI f b hF).prob
          ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
            (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
              rt.theta B hpos hE D K hU yI f z' b)) < ε)) ≤ ε := by
  exact ordering_loss (rt.condZLaw B hpos hE D K hU yI f b hF)
    (rt.Gamma B hpos hE D K h hU yI hyB τ f b)
    (fun z => rt.theta B hpos hE D K hU yI f z b) hε

lemma marginal_loss
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) {ε : ℝ} (hε : 0 < ε) (hn : 0 < B.n) :
    (rt.innerPhaseLaw B hpos hE D K).prob
      (Finset.univ.filter (fun ω : rt.Sample U =>
        rt.sigma B hpos hE D K hU yI (rt.localW Uset ω) (ω.1 yI) <
          ε / (B.n : ℝ))) ≤ ε := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let t : ℝ := ε / (B.n : ℝ)
  let Wf : rt.Sample U → (↥(rt.Rset Uset) → U) := fun ω => rt.localW Uset ω
  let Xf : rt.Sample U → U := fun ω => ω.1 yI
  let E : Finset (rt.Sample U) :=
    Finset.univ.filter (fun ω => rt.sigma B hpos hE D K hU yI (Wf ω) (Xf ω) < t)
  let F : (↥(rt.Rset Uset) → U) → Finset (rt.Sample U) := fun f => rt.eventW D hU f
  change p.prob E ≤ ε
  have hNpos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < t := by
    dsimp [t]
    exact div_pos hε hNpos
  have hfilter : ∀ f : ↥(rt.Rset Uset) → U,
      Finset.univ.filter (fun ω : rt.Sample U => Wf ω = f) = F f := by
    intro f
    dsimp [F]
    exact (rt.eventW_eq_localW D hU f).symm
  have hdecomp : p.prob E =
      ∑ f : ↥(rt.Rset Uset) → U, p.prob (E ∩ F f) := by
    have h := prob_eq_sum_prob_fiber p E Wf
    simp_rw [hfilter] at h
    exact h
  have hsumW : (∑ f : ↥(rt.Rset Uset) → U, p.prob (F f)) = 1 := by
    have h := prob_eq_sum_prob_fiber p Finset.univ Wf
    rw [FinProb.prob_univ] at h
    simp_rw [hfilter] at h
    simpa using h.symm
  have hinner : ∀ f : ↥(rt.Rset Uset) → U,
      p.prob (E ∩ F f) ≤ p.prob (F f) * ε := by
    intro f
    let s := F f
    have h1 : p.prob (E ∩ s) = p.prob s * condProb p s E := by
      rw [Finset.inter_comm E s]
      exact prob_inter_eq_prob_mul_condProb p s E
    rw [h1]
    have hcond : condProb p s E ≤ ε := by
      have hXyb : ∀ b : U,
          Finset.univ.filter (fun ω : rt.Sample U => Xf ω = b) =
            rt.eventXy yI b := by
        intro b
        dsimp [Xf]
        rfl
      have hEventXy : ∀ b : U, rt.eventXy yI b =
          Finset.univ.filter (fun ω : rt.Sample U => ω.1 yI = b) := by
        intro b
        rfl
      have hs_eq : s = Finset.univ.filter (fun ω : rt.Sample U => Wf ω = f) := by
        dsimp [s, F]
        exact rt.eventW_eq_localW D hU f
      have hterm : ∀ b : U,
          condProb p s (E ∩ rt.eventXy yI b) =
            (if rt.sigma B hpos hE D K hU yI f b < t then
              rt.sigma B hpos hE D K hU yI f b else 0) := by
        intro b
        by_cases hC : rt.sigma B hpos hE D K hU yI f b < t
        · rw [if_pos hC]
          have hset : s ∩ (E ∩ rt.eventXy yI b) = s ∩ rt.eventXy yI b := by
            rw [hs_eq, hEventXy b]
            ext ω
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
              true_and, E]
            constructor
            · rintro ⟨hW, hE, hX⟩
              exact ⟨hW, hX⟩
            · rintro ⟨hW, hX⟩
              refine ⟨hW, ?_, hX⟩
              simpa [Wf, Xf, hW, hX] using hC
          unfold condProb sigma
          rw [hset]
          rfl
        · rw [if_neg hC]
          have hset : s ∩ (E ∩ rt.eventXy yI b) = ∅ := by
            rw [hs_eq, hEventXy b]
            ext ω
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
              true_and, E, Finset.notMem_empty, iff_false]
            rintro ⟨hW, hE, hX⟩
            exact hC (by simpa [Wf, Xf, hW, hX] using hE)
          unfold condProb
          rw [hset]
          simp
      have hcond_eq : condProb p s E =
          ∑ b : U, (if rt.sigma B hpos hE D K hU yI f b < t then
            rt.sigma B hpos hE D K hU yI f b else 0) := by
        rw [condProb_eq_sum_condProb_fiber p s E Xf]
        simp_rw [hXyb]
        exact Finset.sum_congr rfl fun b _ => hterm b
      let S : Finset U :=
        Finset.univ.filter (fun b : U => rt.sigma B hpos hE D K hU yI f b < t)
      have hsum_if : (∑ b : U,
          (if rt.sigma B hpos hE D K hU yI f b < t then
            rt.sigma B hpos hE D K hU yI f b else 0)) =
          ∑ b ∈ S, rt.sigma B hpos hE D K hU yI f b := by
        dsimp [S]
        rw [← Finset.sum_filter]
      have hinner_bound : (∑ b ∈ S, rt.sigma B hpos hE D K hU yI f b) ≤ ε := by
        calc
          (∑ b ∈ S, rt.sigma B hpos hE D K hU yI f b) ≤
              ∑ b ∈ S, t := by
            refine Finset.sum_le_sum fun b hb => ?_
            exact le_of_lt (Finset.mem_filter.mp hb).2
          _ = (S.card : ℝ) * t := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B.n : ℝ) * t := by
            have hcard_nat : S.card ≤ B.n := Finset.card_le_univ S
            have hcard : (S.card : ℝ) ≤ (B.n : ℝ) := by exact_mod_cast hcard_nat
            exact mul_le_mul_of_nonneg_right hcard (le_of_lt htpos)
          _ = ε := by
            dsimp [t]
            field_simp [hNpos.ne']
      rw [hcond_eq]
      exact le_trans (le_of_eq hsum_if) hinner_bound
    exact mul_le_mul_of_nonneg_left hcond (p.prob_nonneg s)
  calc
    p.prob E = ∑ f : ↥(rt.Rset Uset) → U, p.prob (E ∩ F f) := hdecomp
    _ ≤ ∑ f : ↥(rt.Rset Uset) → U, p.prob (F f) * ε :=
        Finset.sum_le_sum fun f _ => hinner f
    _ = (∑ f : ↥(rt.Rset Uset) → U, p.prob (F f)) * ε := by
        rw [Finset.sum_mul]
    _ = ε := by rw [hsumW, one_mul]

lemma prob_inter_zOnB_preimage
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (T : Finset (↥(rt.Bset Uset \ {yI.1}) → U)) :
    (rt.innerPhaseLaw B hpos hE D K).prob
      ((rt.eventW D hU f ∩ rt.eventXy yI b) ∩
        Finset.univ.filter (fun ω : rt.Sample U =>
          rt.zOnB Uset yI.1 ω.1 ∈ T)) =
      (rt.innerPhaseLaw B hpos hE D K).prob
          (rt.eventW D hU f ∩ rt.eventXy yI b) *
        (rt.condZLaw B hpos hE D K hU yI f b hF).prob T := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let F := rt.eventW D hU f ∩ rt.eventXy yI b
  let Zfun : rt.Sample U → (↥(rt.Bset Uset \ {yI.1}) → U) :=
    fun ω => rt.zOnB Uset yI.1 ω.1
  have hmap : (rt.condZLaw B hpos hE D K hU yI f b hF).prob T =
      (p.cond F hF).prob
        (Finset.univ.filter (fun ω : rt.Sample U => Zfun ω ∈ T)) := by
    unfold condZLaw
    exact FinProb.prob_map (p.cond F hF) Zfun T
  rw [hmap]
  rw [FinProb.cond_prob p F
    (Finset.univ.filter (fun ω : rt.Sample U => Zfun ω ∈ T)) hF]
  rw [mul_div_cancel₀ _ (ne_of_gt hF)]

noncomputable def badOrderingEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω =>
    let f := rt.localW Uset ω
    let b := ω.1 yI
    let F := rt.eventW D hU f ∩ rt.eventXy yI b
    if hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob F then
      let z0 := rt.zOnB Uset yI.1 ω.1
      z0 ∈ (rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter (fun z =>
        (rt.condZLaw B hpos hE D K hU yI f b hF).prob
          ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
            (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
              rt.theta B hpos hE D K hU yI f z' b)) < ε)
    else False)

lemma badOrdering_prob_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε) ≤ ε := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let E := rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε
  let Y : rt.Sample U → (↥(rt.Rset Uset) → U) × U :=
    fun ω => (rt.localW Uset ω, ω.1 yI)
  let F : (↥(rt.Rset Uset) → U) → U → Finset (rt.Sample U) :=
    fun f b => rt.eventW D hU f ∩ rt.eventXy yI b
  have hfilter : ∀ (f : ↥(rt.Rset Uset) → U) (b : U),
      Finset.univ.filter (fun ω : rt.Sample U => Y ω = (f, b)) = F f b := by
    intro f b
    ext ω
    have hExy : rt.eventXy yI b =
        Finset.univ.filter (fun ω : rt.Sample U => ω.1 yI = b) := rfl
    simp only [Y, F, hExy, rt.eventW_eq_localW D hU f, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_inter, Prod.mk.injEq]
  have hdecomp : p.prob E =
      ∑ y : (↥(rt.Rset Uset) → U) × U, p.prob (E ∩ F y.1 y.2) := by
    have h := prob_eq_sum_prob_fiber p E Y
    simp_rw [hfilter] at h
    exact h
  have hsum : (∑ y : (↥(rt.Rset Uset) → U) × U, p.prob (F y.1 y.2)) = 1 := by
    have h := prob_eq_sum_prob_fiber p Finset.univ Y
    rw [FinProb.prob_univ] at h
    simp_rw [hfilter] at h
    simpa using h.symm
  have hinner : ∀ y : (↥(rt.Rset Uset) → U) × U,
      p.prob (E ∩ F y.1 y.2) ≤ p.prob (F y.1 y.2) * ε := by
    rintro ⟨f, b⟩
    by_cases hF : 0 < p.prob (F f b)
    · let T : Finset (↥(rt.Bset Uset \ {yI.1}) → U) :=
        (rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter (fun z =>
          (rt.condZLaw B hpos hE D K hU yI f b hF).prob
            ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
              (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
                rt.theta B hpos hE D K hU yI f z' b)) < ε)
      have hEeq : E ∩ F f b =
          F f b ∩ Finset.univ.filter (fun ω : rt.Sample U =>
            rt.zOnB Uset yI.1 ω.1 ∈ T) := by
        ext ω
        by_cases hωF : ω ∈ F f b
        · have hloc : rt.localW Uset ω = f := by
            have hmem := (Finset.mem_inter.mp hωF).1
            rw [rt.eventW_eq_localW D hU f] at hmem
            simpa using (Finset.mem_filter.mp hmem).2
          have hExy : rt.eventXy yI b =
              Finset.univ.filter (fun ω : rt.Sample U => ω.1 yI = b) := rfl
          have hxy : ω.1 yI = b := by
            have hmem := (Finset.mem_inter.mp hωF).2
            rw [hExy] at hmem
            simpa using (Finset.mem_filter.mp hmem).2
          have hFω : 0 < p.prob
              (rt.eventW D hU (rt.localW Uset ω) ∩
                rt.eventXy yI (ω.1 yI)) := by
            simpa [hloc, hxy] using hF
          have hωW : ω ∈ rt.eventW D hU f := (Finset.mem_inter.mp hωF).1
          have hωX : ω ∈ rt.eventXy yI b := (Finset.mem_inter.mp hωF).2
          simp only [E, F, badOrderingEvent, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_univ, true_and, hωF, hωW, hωX, hF, hloc, hxy, T]
          rw [dif_pos hF]
          tauto
        · simp [hωF]
      rw [hEeq, rt.prob_inter_zOnB_preimage B hpos hE D K hU yI f b hF T]
      apply mul_le_mul_of_nonneg_left _ (p.prob_nonneg (F f b))
      exact rt.ordering_loss_condZ B hpos hE D K hU yI hyB h τ f b hF hε
    · have hzero : p.prob (F f b) = 0 :=
        le_antisymm (le_of_not_gt hF) (p.prob_nonneg (F f b))
      have hle := p.prob_mono
        (Finset.inter_subset_right : E ∩ F f b ⊆ F f b)
      rw [hzero] at hle
      simpa [hzero] using hle
  calc
    p.prob E = ∑ y : (↥(rt.Rset Uset) → U) × U, p.prob (E ∩ F y.1 y.2) := hdecomp
    _ ≤ ∑ y : (↥(rt.Rset Uset) → U) × U, p.prob (F y.1 y.2) * ε :=
        Finset.sum_le_sum fun y _ => hinner y
    _ = (∑ y : (↥(rt.Rset Uset) → U) × U, p.prob (F y.1 y.2)) * ε := by
        rw [Finset.sum_mul]
    _ = ε := by rw [hsum, one_mul]

noncomputable def badMarginalEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (ε : ℝ) : Finset (rt.Sample U) :=
  Finset.univ.filter (fun ω =>
    rt.sigma B hpos hE D K hU yI (rt.localW Uset ω) (ω.1 yI) <
      ε / (B.n : ℝ))

noncomputable def goodEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ) : Finset (rt.Sample U) :=
  Finset.univ \ (rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε ∪
    rt.badMarginalEvent B hpos hE D K hU yI ε)

lemma goodEvent_phase_prob_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (hn : 0 < B.n) {ε : ℝ} (hε : 0 < ε) :
    c0 - 2 * ε ≤
      (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.phaseEvent B hpos hE D hDI K h τ ∩
          rt.goodEvent B hpos hE D K hU yI hyB h τ ε) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let badO := rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε
  let badM := rt.badMarginalEvent B hpos hE D K hU yI ε
  let good := rt.goodEvent B hpos hE D K hU yI hyB h τ ε
  let phase := rt.phaseEvent B hpos hE D hDI K h τ
  have hgood : good = Finset.univ \ (badO ∪ badM) := rfl
  have hbadO : p.prob badO ≤ ε :=
    rt.badOrdering_prob_le B hpos hE D K hU yI hyB h τ hε
  have hbadM : p.prob badM ≤ ε :=
    rt.marginal_loss B hpos hE D K hU yI hε hn
  have hsubset : phase \ good ⊆ badO ∪ badM := by
    intro ω hω
    have hnot : ω ∉ good := (Finset.mem_sdiff.mp hω).2
    have hnot' : ω ∉ Finset.univ \ (badO ∪ badM) := by simpa [hgood] using hnot
    by_contra h
    exact hnot' (by simp [h])
  have hdiff : p.prob (phase \ good) ≤ p.prob (badO ∪ badM) :=
    p.prob_mono hsubset
  have hunion : p.prob (badO ∪ badM) ≤ p.prob badO + p.prob badM := by
    have hdisj : Disjoint badO (badM \ badO) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp hx').2 hx
    have heq : badO ∪ badM = badO ∪ (badM \ badO) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [heq, FinProb.prob_union_of_disjoint p hdisj]
    have hle := p.prob_mono (Finset.sdiff_subset : badM \ badO ⊆ badM)
    linarith
  have hsplit : p.prob (phase ∩ good) = p.prob phase - p.prob (phase \ good) := by
    have h := FinProb.prob_inter_add_prob_sdiff p phase good
    linarith
  have hphase_prob : c0 ≤ p.prob phase := hphase.2.2.2.2.2
  calc
    c0 - 2 * ε ≤ p.prob phase - (p.prob badO + p.prob badM) := by
      linarith
    _ ≤ p.prob phase - p.prob (phase \ good) := by
      linarith
    _ = p.prob (phase ∩ good) := hsplit.symm

lemma localData_eq_of_phaseCoords_eq
    (D : Finset V) (hDI : D ⊆ rt.I)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    {ω ω' : rt.Sample U}
    (hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI ω') :
    rt.localW Uset ω' = rt.localW Uset ω ∧
      ω'.1 yI = ω.1 yI ∧
      rt.zOnB Uset yI.1 ω'.1 = rt.zOnB Uset yI.1 ω.1 := by
  classical
  have hωF : ω ∈ rt.phaseFiber D hDI (rt.phaseCoords D hDI ω) :=
    (rt.mem_phaseFiber).mpr rfl
  have hω'F : ω' ∈ rt.phaseFiber D hDI (rt.phaseCoords D hDI ω) :=
    (rt.mem_phaseFiber).mpr hcoords.symm
  have hW : rt.localW Uset ω' = rt.localW Uset ω := by
    rw [rt.localW_of_phaseFiber hω'F ⟨Uset, hU⟩,
      rt.localW_of_phaseFiber hωF ⟨Uset, hU⟩]
  have hyD : yI.1 ∈ D := rt.component_Bset_subset_D hU hyB
  have hXy : ω'.1 yI = ω.1 yI := by
    have h := congrFun hcoords.symm (Sum.inl ⟨yI.1, hyD⟩)
    change ω'.1 ⟨yI.1, hDI hyD⟩ = ω.1 ⟨yI.1, hDI hyD⟩ at h
    have hyI : (⟨yI.1, hDI hyD⟩ : ↥rt.I) = yI := Subtype.ext rfl
    simpa [hyI] using h
  have hz : rt.zOnB Uset yI.1 ω'.1 = rt.zOnB Uset yI.1 ω.1 := by
    funext b
    have hbB : b.1 ∈ rt.Bset Uset := (Finset.mem_sdiff.mp b.2).1
    have hbD : b.1 ∈ D := rt.component_Bset_subset_D hU hbB
    have h := congrFun hcoords.symm (Sum.inl ⟨b.1, hbD⟩)
    change ω'.1 ⟨b.1, hDI hbD⟩ = ω.1 ⟨b.1, hDI hbD⟩ at h
    have hbeq : (⟨b.1, hDI hbD⟩ : ↥rt.I) =
        ⟨b.1, rt.Bset_subset_I Uset hbB⟩ := Subtype.ext rfl
    rw [hbeq] at h
    exact h
  exact ⟨hW, hXy, hz⟩

lemma badMarginalEvent_iff_of_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset) (ε : ℝ)
    {ω ω' : rt.Sample U}
    (hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI ω') :
    (ω ∈ rt.badMarginalEvent B hpos hE D K hU yI ε ↔
      ω' ∈ rt.badMarginalEvent B hpos hE D K hU yI ε) := by
  obtain ⟨hW, hXy, _⟩ := rt.localData_eq_of_phaseCoords_eq D hDI hU yI hyB hcoords
  simp only [badMarginalEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hW, hXy]

lemma badOrderingEvent_iff_of_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {ω ω' : rt.Sample U}
    (hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI ω') :
    (ω ∈ rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε ↔
      ω' ∈ rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε) := by
  obtain ⟨hW, hXy, hz⟩ :=
    rt.localData_eq_of_phaseCoords_eq D hDI hU yI hyB hcoords
  simp only [badOrderingEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hW, hXy, hz]

lemma goodEvent_iff_of_phaseCoords_eq
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    {ω ω' : rt.Sample U}
    (hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI ω') :
    (ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε ↔
      ω' ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε) := by
  have hO := rt.badOrderingEvent_iff_of_phaseCoords_eq
    B hpos hE D hDI K hU yI hyB h τ ε hcoords
  have hM := rt.badMarginalEvent_iff_of_phaseCoords_eq
    B hpos hE D hDI K hU yI hyB ε hcoords
  simp only [goodEvent, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
    true_and, not_or]
  rw [hO, hM]

lemma acceptedMass_goodEvent_ge (B : BipartiteHost U)
    (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    {ε : ℝ} (hε : 0 < ε) (hn : 0 < B.n) :
    (c0 - 2 * ε) * τ ^ (Fintype.card (↥(rt.components D))) ≤
      ∑ l ∈ (rt.phaseEvent B hpos hE D hDI K h τ ∩
          rt.goodEvent B hpos hE D K hU yI hyB h τ ε).image
            (rt.phaseCoords D hDI),
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let G := rt.phaseEvent B hpos hE D hDI K h τ ∩
    rt.goodEvent B hpos hE D K hU yI hyB h τ ε
  let Lset := G.image (rt.phaseCoords D hDI)
  let s : ℕ := Fintype.card (↥(rt.components D))
  have hG_eq : G = Lset.biUnion (fun l => rt.phaseFiber D hDI l) := by
    ext ω
    constructor
    · intro hω
      have hcoord : rt.phaseCoords D hDI ω ∈ Lset :=
        Finset.mem_image.mpr ⟨ω, hω, rfl⟩
      exact Finset.mem_biUnion.mpr
        ⟨rt.phaseCoords D hDI ω, hcoord, (rt.mem_phaseFiber).mpr rfl⟩
    · intro hω
      rw [Finset.mem_biUnion] at hω
      obtain ⟨l, hl, hωl⟩ := hω
      obtain ⟨ω', hω'G, hω'l⟩ := Finset.mem_image.mp hl
      have hcoords : rt.phaseCoords D hDI ω = rt.phaseCoords D hDI ω' :=
        (rt.mem_phaseFiber.mp hωl).trans hω'l.symm
      have hω'G' : ω' ∈ rt.phaseEvent B hpos hE D hDI K h τ ∩
          rt.goodEvent B hpos hE D K hU yI hyB h τ ε := by
        simpa [G] using hω'G
      have hω'phase : ω' ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
        (Finset.mem_inter.mp hω'G').1
      have hω'good : ω' ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε :=
        (Finset.mem_inter.mp hω'G').2
      change ω ∈ rt.phaseEvent B hpos hE D hDI K h τ ∩
        rt.goodEvent B hpos hE D K hU yI hyB h τ ε
      apply Finset.mem_inter.mpr
      refine ⟨?_, ?_⟩
      · exact rt.phaseEvent_of_phaseCoords_eq B hpos hE D hDI K h τ
          hcoords.symm hω'phase
      · exact (rt.goodEvent_iff_of_phaseCoords_eq B hpos hE D hDI K hU yI hyB
          h τ ε hcoords.symm).mp hω'good
  have hdisj : (↑Lset : Set (↥D ⊕ ↥(rt.Rset (rt.I \ D)) → U)).PairwiseDisjoint
      (fun l => rt.phaseFiber D hDI l) := by
    intro l _ l' _ hne
    exact rt.phaseFiber_disjoint hne
  have hprobG : p.prob G = ∑ l ∈ Lset, p.prob (rt.phaseFiber D hDI l) := by
    rw [hG_eq, FinProb.prob]
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro l _
    rw [FinProb.prob]
  have hfib_le : ∀ l ∈ Lset,
      τ ^ s * p.prob (rt.phaseFiber D hDI l) ≤
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) := by
    intro l hl
    obtain ⟨ω, hωG, hωl⟩ := Finset.mem_image.mp hl
    have hωG' : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ ∩
        rt.goodEvent B hpos hE D K hU yI hyB h τ ε := by
      simpa [G] using hωG
    have hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ :=
      (Finset.mem_inter.mp hωG').1
    have hωF : ω ∈ rt.phaseFiber D hDI l := (rt.mem_phaseFiber).mpr hωl
    have hx0 : ω.1 ∈ rt.innerFiber D hDI l := by
      have hωF' := hωF
      rw [rt.phaseFiber_eq_product] at hωF'
      exact (Finset.mem_product.mp hωF').1
    exact rt.acceptedMass_phaseFiber_ge_tau_pow B hpos hE D hDI K h δ τ c0
      hphase l ω.1 hx0 ω hωF hωphase
  have hsum : τ ^ s * p.prob G =
      ∑ l ∈ Lset, τ ^ s * p.prob (rt.phaseFiber D hDI l) := by
    rw [hprobG, Finset.mul_sum]
  have hprob_ge : c0 - 2 * ε ≤ p.prob G :=
    rt.goodEvent_phase_prob_ge B hpos hE D hDI K h δ τ c0 hphase hU yI hyB
      hn hε
  have hτpow : 0 ≤ τ ^ s := pow_nonneg (le_of_lt hphase.1) _
  have hstep : (c0 - 2 * ε) * τ ^ s ≤ p.prob G * τ ^ s :=
    mul_le_mul_of_nonneg_right hprob_ge hτpow
  calc
    (c0 - 2 * ε) * τ ^ s ≤ p.prob G * τ ^ s := hstep
    _ = τ ^ s * p.prob G := by ring
    _ = ∑ l ∈ Lset, τ ^ s * p.prob (rt.phaseFiber D hDI l) := hsum
    _ ≤ ∑ l ∈ Lset,
        rt.acceptedMass B hpos hE D hDI K h l (rt.phaseFiber D hDI l) :=
      Finset.sum_le_sum hfib_le

noncomputable def resampleComparisonEvent
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (f : ↥(rt.Rset Uset) → U) (b : U)
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    Finset (rt.ResampleData U Uset yI) :=
  Finset.univ.filter (fun p =>
    match p.1 with
    | none => False
    | some z' =>
        rt.theta B hpos hE D K hU yI f z b ≤
          rt.theta B hpos hE D K hU yI f z' b)

lemma resamplingLaw_prob_comparison
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (f : ↥(rt.Rset Uset) → U) (b : U)
    (hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.eventW D hU f ∩ rt.eventXy yI b))
    (z : ↥(rt.Bset Uset \ {yI.1}) → U) :
    (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        f b hF).prob
      (rt.resampleComparisonEvent B hpos hE D K hU yI f b z) =
      (rt.condZLaw B hpos hE D K hU yI f b hF).prob
        ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
          (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
            rt.theta B hpos hE D K hU yI f z' b)) := by
  classical
  let R := rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    f b hF
  let G := rt.Gamma B hpos hE D K h hU yI hyB τ f b
  let T := G.filter (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
    rt.theta B hpos hE D K hU yI f z' b)
  let C := rt.resampleComparisonEvent B hpos hE D K hU yI f b z
  have hsum : (∑ p : rt.ResampleData U Uset yI,
      if p ∈ C then R.mass p else 0) =
      ∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
        if z' ∈ T then ∑ a1 : U, ∑ a2 : U,
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_option]
    have hnone : (∑ a1 : U, ∑ a2 : U,
        if (none, a1, a2) ∈ C then R.mass (none, a1, a2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a1 _
      apply Finset.sum_eq_zero
      intro a2 _
      have hnot : (none, a1, a2) ∉ C := by
        change (none, a1, a2) ∉ Finset.univ.filter
          (fun p : rt.ResampleData U Uset yI =>
            match p.1 with
            | none => False
            | some z'' => rt.theta B hpos hE D K hU yI f z b ≤
                rt.theta B hpos hE D K hU yI f z'' b)
        simp
      simp [hnot]
    rw [hnone, zero_add]
    apply Finset.sum_congr rfl
    intro z' _
    have hsome : (∑ a1 : U, ∑ a2 : U,
        if (some z', a1, a2) ∈ C then R.mass (some z', a1, a2) else 0) =
        ∑ a1 : U, ∑ a2 : U,
          if rt.theta B hpos hE D K hU yI f z b ≤
              rt.theta B hpos hE D K hU yI f z' b then
            rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2 else 0 := by
      apply Finset.sum_congr rfl
      intro a1 _
      apply Finset.sum_congr rfl
      intro a2 _
      by_cases ht : rt.theta B hpos hE D K hU yI f z b ≤
          rt.theta B hpos hE D K hU yI f z' b
      · have hmem : (some z', a1, a2) ∈ C := by
          change (some z', a1, a2) ∈ Finset.univ.filter
            (fun p : rt.ResampleData U Uset yI =>
              match p.1 with
              | none => False
              | some z'' => rt.theta B hpos hE D K hU yI f z b ≤
                  rt.theta B hpos hE D K hU yI f z'' b)
          simp [ht]
        rw [if_pos hmem, if_pos ht]
        change R.mass (some z', a1, a2) =
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2
        rfl
      · have hmem : (some z', a1, a2) ∉ C := by
          change (some z', a1, a2) ∉ Finset.univ.filter
            (fun p : rt.ResampleData U Uset yI =>
              match p.1 with
              | none => False
              | some z'' => rt.theta B hpos hE D K hU yI f z b ≤
                  rt.theta B hpos hE D K hU yI f z'' b)
          simp [ht]
        rw [if_neg hmem, if_neg ht]
    rw [hsome]
    by_cases hG : z' ∈ G
    · by_cases ht : rt.theta B hpos hE D K hU yI f z b ≤
          rt.theta B hpos hE D K hU yI f z' b
      · have hzT : z' ∈ T := by simp [T, hG, ht]
        simp [hzT, ht]
      · have hzT : z' ∉ T := by simp [T, hG, ht]
        simp [hzT, ht]
    · have hzT : z' ∉ T := by simp [T, hG]
      have hQ0 : ∀ a1 a2 : U,
          rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2 = 0 := by
        intro a1 a2
        unfold Q
        have hG' : z' ∉ rt.Gamma B hpos hE D K h hU yI hyB τ f b := by
          simpa [G] using hG
        simp [hG']
      simp [hzT, hQ0]
  have hprob : R.prob C =
      ∑ p : rt.ResampleData U Uset yI, if p ∈ C then R.mass p else 0 := by
    rw [FinProb.prob]
    conv_rhs => rw [← Finset.sum_filter]
    congr 1
    ext p
    simp
  change R.prob C = (rt.condZLaw B hpos hE D K hU yI f b hF).prob
    ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
      (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
        rt.theta B hpos hE D K hU yI f z' b))
  rw [hprob, hsum]
  have hinner : ∀ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
      (∑ a1 : U, ∑ a2 : U,
        rt.Q B hpos hE D K h hU uI yI hyB τ f b z' a1 a2) =
        if z' ∈ G then rt.condZ_WX B hpos hE D K hU yI f b z' else 0 := by
    intro z'
    exact rt.Q_double_sum B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB f b z'
  simp_rw [hinner]
  have hsum2 : (∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
      if z' ∈ T then (if z' ∈ G then
        rt.condZ_WX B hpos hE D K hU yI f b z' else 0) else 0) =
      ∑ z' ∈ T, rt.condZ_WX B hpos hE D K hU yI f b z' := by
    have hpoint : ∀ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
        (if z' ∈ T then (if z' ∈ G then
          rt.condZ_WX B hpos hE D K hU yI f b z' else 0) else 0) =
        (if z' ∈ T then rt.condZ_WX B hpos hE D K hU yI f b z' else 0) := by
      intro z'
      by_cases hz : z' ∈ T
      · have hG : z' ∈ G := by
          have hz' := hz
          simp only [T, Finset.mem_filter] at hz'
          exact hz'.1
        rw [if_pos hz, if_pos hz, if_pos hG]
      · rw [if_neg hz, if_neg hz]
    calc
      (∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
          if z' ∈ T then (if z' ∈ G then
            rt.condZ_WX B hpos hE D K hU yI f b z' else 0) else 0)
          = ∑ z' : (↥(rt.Bset Uset \ {yI.1}) → U),
              if z' ∈ T then rt.condZ_WX B hpos hE D K hU yI f b z' else 0 :=
            Finset.sum_congr rfl fun z' _ => hpoint z'
      _ = ∑ z' ∈ T, rt.condZ_WX B hpos hE D K hU yI f b z' := by
            rw [← Finset.sum_filter]
            congr 1
            ext z'
            simp
  rw [hsum2]
  change (∑ z' ∈ T, rt.condZ_WX B hpos hE D K hU yI f b z') =
    (rt.condZLaw B hpos hE D K hU yI f b hF).prob T
  rw [FinProb.prob]
  apply Finset.sum_congr rfl
  intro z' _
  exact (rt.condZLaw_mass B hpos hE D K hU yI f b hF z').symm

lemma phaseEvent_localEvent_pos
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (ω : rt.Sample U)
    (hω : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ) :
    0 < (rt.innerPhaseLaw B hpos hE D K).prob
      (rt.localEvent hU (rt.localW Uset ω) (rt.localB Uset ω)) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  have hpred : rt.phaseEventPred B hpos hE D hDI K h τ ω :=
    (Finset.mem_filter.mp hω).2
  have hmean : τ ≤ rt.phaseMean B hpos hE D K h hU
      (rt.localW Uset ω) (rt.localB Uset ω) := hpred.2 Uset hU
  by_contra hnotpos
  have hzero : p.prob (rt.localEvent hU (rt.localW Uset ω) (rt.localB Uset ω)) = 0 :=
    le_antisymm (le_of_not_gt hnotpos) (p.prob_nonneg _)
  have hmean0 : rt.phaseMean B hpos hE D K h hU
      (rt.localW Uset ω) (rt.localB Uset ω) = 0 := by
    unfold phaseMean
    rw [FinProb.condExpect, hzero]
    simp
  linarith [hphase.1]

lemma good_implies_sigma_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (K : (J : Finset V) → RootKernel (U := U) rt J)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (yI : ↥rt.I) (hyB : yI.1 ∈ rt.Bset Uset)
    (h : rt.PhaseWeights U) (τ ε : ℝ)
    (ω : rt.Sample U)
    (hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε) :
    ε / (B.n : ℝ) ≤
      rt.sigma B hpos hE D K hU yI (rt.localW Uset ω) (ω.1 yI) := by
  classical
  have hgood := hωgood
  simp only [goodEvent, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
    true_and, not_or] at hgood
  obtain ⟨_, hnotBadM⟩ := hgood
  by_contra hc
  have hmem : ω ∈ rt.badMarginalEvent B hpos hE D K hU yI ε := by
    simp only [badMarginalEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_not_ge hc
  exact hnotBadM hmem

lemma good_implies_resampling_comparison_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    {ε : ℝ} (hε : 0 < ε)
    (ω : rt.Sample U)
    (hωphase : ω ∈ rt.phaseEvent B hpos hE D hDI K h τ)
    (hωgood : ω ∈ rt.goodEvent B hpos hE D K hU yI hyB h τ ε)
    :
    ∃ hF : 0 < (rt.innerPhaseLaw B hpos hE D K).prob
        (rt.eventW D hU (rt.localW Uset ω) ∩ rt.eventXy yI (ω.1 yI)),
      ε ≤ (rt.resamplingLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU
        hyB (rt.localW Uset ω) (ω.1 yI) hF).prob
          (rt.resampleComparisonEvent B hpos hE D K hU yI
            (rt.localW Uset ω) (ω.1 yI) (rt.zOnB Uset yI.1 ω.1)) := by
  classical
  let p := rt.innerPhaseLaw B hpos hE D K
  let f := rt.localW Uset ω
  let b := ω.1 yI
  let z := rt.zOnB Uset yI.1 ω.1
  have hpred : rt.phaseEventPred B hpos hE D hDI K h τ ω :=
    (Finset.mem_filter.mp hωphase).2
  have hmean : τ ≤ rt.phaseMean B hpos hE D K h hU f (rt.localB Uset ω) := by
    simpa [f] using hpred.2 Uset hU
  have hBlocal : rt.localB Uset ω = rt.boundaryRecord Uset yI b z := by
    apply (rt.localB_eq_boundaryRecord_iff yI hyB ω b z).mpr
    exact ⟨rfl, rfl⟩
  have hlocpos : 0 < p.prob (rt.localEvent hU f (rt.localB Uset ω)) := by
    simpa [f] using rt.phaseEvent_localEvent_pos B hpos hE D hDI K h δ τ c0
      hphase hU yI hyB ω hωphase
  have hF : 0 < p.prob (rt.eventW D hU f ∩ rt.eventXy yI b) := by
    have hle : p.prob (rt.localEvent hU f (rt.localB Uset ω)) ≤
        p.prob (rt.eventW D hU f ∩ rt.eventXy yI b) := by
      apply p.prob_mono
      rw [hBlocal, rt.localEvent_boundaryRecord D hU yI hyB f b z]
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    linarith
  have hzΓ : z ∈ rt.Gamma B hpos hE D K h hU yI hyB τ f b := by
    simp only [Gamma, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · have hpos' : 0 < p.prob (rt.localEvent hU f (rt.boundaryRecord Uset yI b z)) := by
        rw [← hBlocal]
        exact hlocpos
      exact hpos'
    · rw [← hBlocal]
      exact hmean
  have hgood := hωgood
  simp only [goodEvent, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
    true_and, not_or] at hgood
  obtain ⟨hnotBadO, _⟩ := hgood
  have hcompare : ε ≤ (rt.condZLaw B hpos hE D K hU yI f b hF).prob
      ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
        (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
          rt.theta B hpos hE D K hU yI f z' b)) := by
    by_contra hlt
    have hlt' : (rt.condZLaw B hpos hE D K hU yI f b hF).prob
        ((rt.Gamma B hpos hE D K h hU yI hyB τ f b).filter
          (fun z' => rt.theta B hpos hE D K hU yI f z b ≤
            rt.theta B hpos hE D K hU yI f z' b)) < ε :=
      lt_of_not_ge hlt
    have hmemBad : ω ∈ rt.badOrderingEvent B hpos hE D K hU yI hyB h τ ε := by
      simp only [badOrderingEvent, Finset.mem_filter, Finset.mem_univ, true_and]
      have hFω : 0 < p.prob
          (rt.eventW D hU (rt.localW Uset ω) ∩ rt.eventXy yI (ω.1 yI)) := by
        simpa [f, b] using hF
      rw [dif_pos hFω]
      refine ⟨?_, ?_⟩
      · have hzΓ' := hzΓ
        simp only [Gamma, Finset.mem_filter, Finset.mem_univ, true_and] at hzΓ'
        simpa only [f, b, z] using hzΓ'
      · simpa only [f, b, z] using hlt'
    exact hnotBadO hmemBad
  have hprob := rt.resamplingLaw_prob_comparison B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB f b hF z
  refine ⟨by simpa [f, b] using hF, ?_⟩
  rw [hprob]
  exact hcompare

end LeafRootedTree

end LeafCondition
