# A Leaf Condition for the Bukh–Conlon Conjecture

Lean 4 formalization of the main theorem of the paper *A leaf condition for the
Bukh–Conlon conjecture*.

The repository is named `A_Leaf_Condition_for_Bukh_Conlon_Conjecture`; the Lean
library and namespace are `LeafCondition`.

## Main theorem

Let $T$ be a finite tree and let $R$ be its set of leaves. Put
$I=V(T)\setminus R$, $m=|I|$, and $\rho=e(T)/m$. For a vertex $v\in I$
write $d_R(v)=|N_T(v)\cap R|$, and let $T_R^k$ denote the $k$-fold rooted
blow-up of $T$, obtained from $k$ disjoint copies of $T$ by identifying
the copies of each root.

A rooted tree $(T,R)$ is *balanced* if
$$
e(T)-e(T-X)\ge \rho |X|
\qquad\text{for every non-empty }X\subseteq I.
$$
Equivalently, $e(T[R\cup S])\le\rho|S|$ for every $S\subseteq I$
(Lemma 2.2 of the paper).

**Theorem 1.3.** Let $(T,R)$ be a balanced rooted tree whose root set is
precisely the set of leaves of $T$. If $d_R(v)\ge2$ for every $v\in I$,
then, for every fixed positive integer $k$,
$$
\mathrm{ex}(n,T_R^k)=O_{T,k}\!\left(n^{\,2-1/\rho}\right).
$$

The implicit constants depend only on $T$ and $k$. This is the upper bound
conjectured by Bukh and Conlon [BC18]. Together with their matching lower bound
it yields $\mathrm{ex}(n,T_R^k)=\Theta_{T,k}(n^{2-1/\rho})$ for all
sufficiently large fixed $k$; the Lean development below proves the upper
bound of Theorem 1.3.

The repository formalizes the proof of Theorem 1.3, namely the embedding
proposition of Section 2 and the conditional-distribution and phase arguments
of Sections 3–4. The corollaries in Section 1, the applications in Section 5,
the reduction from general independent root sets in Section 6, and the remarks
in Section 7 are not part of the formalization.

The final deduction first applies the exact regularisation lemma (Lemma 2.3, a
consequence of Theorem 1.15 of [CJMM26]) to obtain a bipartite regular
subgraph, and then applies the embedding proposition
(Proposition 2.8) with $\kappa=1$. The embedding proposition is proved by
induction on $m=|I|$ with an inner induction on the pending set $D$. The inner
induction uses the phase definition (Definition 3.1), the one-boundary lemma
(Lemma 3.2), component choice (Lemma 3.3), the interface law (Lemma 3.4), the
resampling estimates (Lemma 3.6), external data (Lemma 3.7), the positive-mass
lemma (Lemma 3.9), the joint-prediction bound (Lemma 3.10), the kernel update
(Lemma 3.11), the maximal-set lemma (Lemma 4.1), and the phase step
(Lemma 4.2).

## Formalization

The main declarations are:

```lean
-- LeafCondition.Statement
theorem theorem_1_3 (rt : LeafRootedTree V)
    (hbal : rt.Balanced)
    (hdeg : ∀ v ∈ rt.I, 2 ≤ rt.dR v) :
    ∀ k : ℕ, 0 < k →
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (rt.blowup k) : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2 - 1 / rt.rho))
```

- `LeafCondition.theorem_1_3_deduction` in `LeafCondition/MainDeduction.lean`
  derives the theorem from the exact regularisation theorem and Proposition 2.8
  with $\kappa=1$.
- `LeafCondition.proposition_2_8` in `LeafCondition/Embedding.lean` is the
  embedding proposition.
- `LeafCondition.exact_regularisation` in `LeafCondition/Axioms.lean` is the
  exact regularisation lemma (Lemma 2.3 of the paper), a consequence of
  Theorem 1.15 of [CJMM26], recorded as an explicit axiom in the bipartite
  form used in the paper.

There is no `sorry` in the development. The only non-standard axiom is the
explicit exact regularisation axiom above. The axiom audit is:

```text
$ lake env lean scripts/AuditAxioms.lean
'LeafCondition.theorem_1_3' depends on axioms: [propext,
 Classical.choice,
 LeafCondition.exact_regularisation,
 Quot.sound]
```

The other three axioms are Lean's standard kernel axioms. Thus the main theorem
is kernel-checked conditional on the cited external exact regularisation
theorem.

## Lean environment and build

- Lean toolchain: `leanprover/lean4:v4.36.0` (see `lean-toolchain`).
- Mathlib4 revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Lake package: `A_Leaf_Condition_for_Bukh_Conlon_Conjecture`; the Lean
  library and namespace are `LeafCondition`.

The `lakefile.toml` in this repository currently uses a local Mathlib checkout
at `../mathlib`, matching the revision above. To build:

```bash
lake build
lake env lean scripts/AuditAxioms.lean
```

For a self-contained GitHub checkout, either place Mathlib at `../mathlib` at
the same revision or replace the `[[require]]` entry by a Git dependency:

```toml
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
```

After changing the dependency, run `lake update`.

The default target is the library `LeafCondition`; a bare `lake build` compiles
the complete development.

The library sources are in `LeafCondition/`, the root module is
`LeafCondition.lean`, and the axiom audit is `scripts/AuditAxioms.lean`.

## Correspondence with the paper

All numbering below is that of the current version of the paper. In particular,
Definition 3.8 is the acceptance event; Lemma 3.9 is the positive-mass lemma;
Lemma 3.10 is the joint-prediction bound; and Lemma 3.11 is the kernel-update
lemma. Earlier drafts used different internal numbers (for example, the
kernel-update lemma was numbered 3.8); the Lean sources and the tables below
use the current numbering.

All module names are relative to the `LeafCondition/` directory. The root module
is `LeafCondition.lean`.

### Section 2: preliminaries and the embedding proposition

| Paper item | Lean modules | Principal declarations and content |
|---|---|---|
| Definition 2.1 (rooted tree, blow-up, density, balancedness) | `Basic`, `Host`, `Regular`, `HostBounds`, `HostNu`, `HostStep`, `Prob`, `ProbExtra`, `Balance` | `LeafRootedTree`, `rho`, `dR`, `eS`, `Balanced`; near-regular host conventions |
| Lemma 2.2 (balance identities) | `Balance`, `TreeCounts` | `balanced_iff_eS`, `eS_eq`; consequences of the leaf-rooted hypothesis |
| Lemma 2.3 (exact regularisation; external) | `Axioms` | `LeafCondition.exact_regularisation` (explicit axiom; CJMM26 Theorem 1.15, in the bipartite form used in the paper) |
| Lemma 2.4 (distribution of a random tree homomorphism) | `TreeLaw`, `TreeRestrict`, `TreeMarginal`, `TreeAtom`, `TreeSubtreeAtom`, `TreeInjective`, `TreeInjectiveMain`, `EdgeLaw`, `TreeBranch`, `TreeSplit`, `PathLaw`, `TreeSubatom`, `HostBounds`, `HostNu`, `HostStep` | `treeHomLaw`, `sum_treeHomMass`, `treeHomLaw_mass_le`; parts (iii)–(vi) of the lemma |
| Lemma 2.5 (initial prediction bound) | `InitialPrediction` | `prob_predictionEvent_le`, `prob_predictionEvent_le_lambda` |
| Lemma 2.6 (packing) | `Packing` | `exists_packing` |
| Definition 2.7 (admissible tree) | `Basic` | `IsAdmissible` |
| Proposition 2.8 (embedding proposition) | `EmbeddingDefs`, `Embedding`, `StarBase`, `BaseViaPhase` | `HasClassPreservingCopy`; `proposition_2_8`; base cases |
| Theorem 1.3 (deduction) | `MainDeduction`, `Statement`, `Axioms` | `theorem_1_3_deduction`, `theorem_1_3` |

### Section 3: conditional distributions and the phase update

| Paper item | Lean modules | Principal declarations and content |
|---|---|---|
| Definition 3.1 (phase) | `PhaseBasic`, `PhaseLaw`, `PhaseDefs`, `PhaseInitial`, `PhaseMarginal`, `PiMarginalComplement`, `PhaseComponentAtom` | sample space `(X_I,W)`, phase law, `IsPhase`, phase event, atom bounds |
| Lemma 3.2 (one-boundary component) | `GraphPruning`, `OneBoundary`, `OneBoundaryContradiction`, `OneBoundarySequence`, `OneBoundaryUpper`, `OneBoundaryCombine`, `OneBoundaryCopy`, `OneBoundaryGroup`, `OneBoundaryMass`, `OneBoundaryPacking`, `OneBoundarySelect`, `Registration`, `UnregisteredBound`, `BranchGeometry` | combinatorial one-boundary exclusion and its sequence form |
| Lemma 3.3 (component choice) | `ComponentChoice`, `QuotientTree`, `ComponentPartition`, `ConnectedI`, `RootedSets`, `SmallTree`, `ForestCount`, `PartitionEquiv`, `BranchGeometry` | quotient tree and the leaf component on the `D` side |
| Lemma 3.4 (interface law) | `PhaseInterface`, `PhaseGeometry`, `PhaseConditional`, `EdgeLaw`, `TreeBranch`, `PhaseMarginal` | conditional law across a pending boundary edge |
| Definition 3.5 (conditional resampling) | `PhaseResampling` | eligible set and the two comparison kernels |
| Lemma 3.6 (resampling estimates) | `ResamplingAlgebra`, `ResamplingCollision`, `PhaseCollisionBounds`, `PhaseRootOldCollisionSharp`, `PhaseClassHomSupport`, `PhaseOldData`, `PhaseMarginalLoss`, `PhaseFactorization`, `PhaseSeparation`, `PhaseInjectivity` | ordering and marginal losses, collision bounds, posterior atom bounds |
| Lemma 3.7 (external data) | `PhaseOutside`, `PhaseExtendedOldMarginal`, `HostUniform`, `RectangleAlgebra` | outside factor, reference kernel, tree split at a boundary vertex |
| Definition 3.8 (acceptance event) | `PhaseAcceptance`, `PhaseExtendedAcceptance`, `PhaseCoinLaw`, `PhaseCoinLawEvent` | acceptance weights, accepted mass, acceptance event |
| Lemma 3.9 (positive mass) | `PhaseAcceptedLaw`, `PhaseAcceptedMassLaw`, `PhaseAcceptedGoodEvent`, `PhaseAcceptedLocalWeight`, `PhaseAcceptedStep` | positivity of the accepted mass and the accepted law |
| Lemma 3.10 (joint-prediction bound) | `PhaseJointPrediction`, `PhaseLeafJointBound`, `HostUniform`, `PhaseOutside`, `PhaseSeparation`, `PhaseFactorization`, `PhaseCollisionBounds` | `jointPredictionMass_le_jointConstant`, `hJointC_of_leaf_component` |
| Lemma 3.11 (kernel update) | `PhaseUpdate`, `KernelUpdate`, `KernelUpdateSelected`, `PhaseNewWeights`, `PhaseNoPairGoodEvent`, `PhaseNoPairMarginal`, `PhaseNoPairWeights`, `PhaseStepAcceptance`, `PhaseStepData`, `PhaseStepLimits`, `PhaseStepMaximal`, `PhaseSupportSequence`, `PhaseSupportStep`, `PhaseSupportStepNoPair`, `PhaseInitialUpdate`, `PhaseAcceptedNewPhase`, `PhaseAcceptedSupportStep`, `PhaseAcceptedPhaseStep`, `PhaseAcceptedStep`, `PhaseAcceptedStepFinal`, `PhaseAcceptedOldBound`, `PhaseAcceptedBranch`, `PhaseConditionalWeight` | new kernels and weights; preservation of phase conditions |

### Section 4: maximal sets, the phase step, and completion

| Paper item | Lean modules | Principal declarations and content |
|---|---|---|
| Lemma 4.1 (maximal predictable set) | `MaximalSet`, `SequenceMaximalSet`, `PhaseMaximalSet`, `PhaseMaximalSetIn`, `PhaseSupportMaximal`, `PhaseSupportMaximalIn`, `PhaseAcceptedMaximal`, `PhaseAcceptedMaximalIn`, `PhaseAcceptedAuto`, `PhaseAcceptedAutoForIn`, `PhaseAcceptedStrictness` | finite and sequence-level maximal-set theorems |
| Lemma 4.2 (phase step) | `PhaseStepFinal`, `PhaseAcceptedStepFinal`, `PhaseAcceptedOldBound`, `PhaseInitialSuccessor`, `PhaseLeafJointBound`, `PhaseUnselectedCombine`, `PhaseAcceptedUnselectedCombine`, `PhaseSequenceAssembly` | successor phase and strict decrease of the pending set |
| Proof of Proposition 2.8 | `Counterexample`, `TerminalPhase`, `PhaseTerminalContradiction`, `PhaseLeafJointBound`, `OneBoundarySequence`, `UnregisteredBound`, `StarBase`, `BaseViaPhase`, `Embedding` | counterexample sequence, initial phase, terminal contradiction, induction on `m` |
| Theorem 1.3 (final deduction) | `MainDeduction`, `Statement`, `Axioms` | exact regularisation plus Proposition 2.8 with $\kappa=1$ |

## Module index

The following index lists the full library. A module can serve several paper
items; the tables above give the item-level correspondence.

### Foundations and Section 2

`Basic`, `Host`, `Regular`, `HostBounds`, `HostNu`, `HostStep`, `Prob`,
`ProbExtra`, `Balance`, `TreeCounts`, `Axioms`, `TreeLaw`, `TreeRestrict`,
`TreeMarginal`, `TreeAtom`, `TreeSubtreeAtom`, `TreeInjective`,
`TreeInjectiveMain`, `EdgeLaw`, `TreeBranch`, `TreeSplit`, `PathLaw`,
`TreeSubatom`, `InitialPrediction`, `Packing`, `EmbeddingDefs`, `Embedding`,
`StarBase`, `BaseViaPhase`, `MainDeduction`, `Statement`.

### Phase definitions, one-boundary, component choice, and the interface law

`PhaseBasic`, `PhaseLaw`, `PhaseDefs`, `PhaseInitial`, `PhaseMarginal`,
`PiMarginalComplement`, `PhaseComponentAtom`, `GraphPruning`, `OneBoundary`,
`OneBoundaryContradiction`, `OneBoundarySequence`, `OneBoundaryUpper`,
`OneBoundaryCombine`, `OneBoundaryCopy`, `OneBoundaryGroup`, `OneBoundaryMass`,
`OneBoundaryPacking`, `OneBoundarySelect`, `Registration`, `UnregisteredBound`,
`BranchGeometry`, `ComponentChoice`, `QuotientTree`, `ComponentPartition`,
`ConnectedI`, `RootedSets`, `SmallTree`, `ForestCount`, `PartitionEquiv`,
`PhaseInterface`, `PhaseGeometry`, `PhaseConditional`.

### Resampling, acceptance, joint prediction, and kernel update

`PhaseResampling`, `PhaseExtendedAcceptance`, `ResamplingAlgebra`,
`ResamplingCollision`, `PhaseCollisionBounds`, `PhaseRootOldCollisionSharp`,
`PhaseClassHomSupport`, `PhaseOldData`, `PhaseMarginalLoss`, `PhaseFactorization`,
`PhaseSeparation`, `PhaseInjectivity`, `PhaseExtendedOldMarginal`, `PhaseOutside`,
`HostUniform`, `RectangleAlgebra`, `PhaseConditionalWeight`, `PhaseAcceptance`,
`PhaseCoinLaw`, `PhaseCoinLawEvent`, `PhaseAcceptedLaw`, `PhaseAcceptedMassLaw`,
`PhaseAcceptedGoodEvent`, `PhaseAcceptedLocalWeight`, `PhaseAcceptedStep`,
`PhaseAcceptedOldRecovery`, `PhaseAcceptedBranch`,
`PhaseAcceptedOldBound`, `PhaseAcceptedNewPhase`, `PhaseAcceptedSupportStep`,
`PhaseAcceptedPhaseStep`, `PhaseAcceptedStepFinal`,
`PhaseAcceptedUnselectedCombine`, `PhaseJointPrediction`, `PhaseLeafJointBound`,
`PhaseSupportEvent`, `PhaseInitialLaw`, `PhaseInitialRecovery`,
`PhaseInitialUpdate`, `PhaseInitialSuccessor`,
`PhaseNewWeights`, `PhaseNoPairGoodEvent`, `PhaseNoPairMarginal`,
`PhaseNoPairWeights`, `PhaseUpdate`, `KernelUpdate`, `KernelUpdateSelected`,
`PhaseStepAcceptance`, `PhaseStepData`, `PhaseStepLimits`, `PhaseStepMaximal`,
`PhaseSupportSequence`, `PhaseSupportStep`, `PhaseSupportStepNoPair`.

### Maximal sets, phase step, and final assembly

`MaximalSet`, `SequenceMaximalSet`, `PhaseMaximalSet`, `PhaseMaximalSetIn`,
`PhaseSupportMaximal`, `PhaseSupportMaximalIn`, `PhaseAcceptedMaximal`,
`PhaseAcceptedMaximalIn`, `PhaseAcceptedAuto`, `PhaseAcceptedAutoForIn`,
`PhaseAcceptedStrictness`,
`PhaseStepFinal`, `PhaseAcceptedStepFinal`, `PhaseAcceptedOldBound`,
`PhaseUnselectedCombine`, `PhaseAcceptedUnselectedCombine`,
`PhaseInitialStrictness`, `PhaseInitialSuccessor`, `PhaseLeafJointBound`, `TerminalPhase`,
`PhaseTerminalContradiction`, `Counterexample`, `PhaseSequenceAssembly`.

## References

- [BC18] B. Bukh and D. Conlon, Rational exponents in extremal graph theory,
  *J. Eur. Math. Soc.* 20 (2018), 1747–1757.
- [CJMM26] D. Chakraborti, O. Janzer, A. Methuku and R. Montgomery, Regular
  subgraphs at every density, *Trans. Amer. Math. Soc.* (2026),
  DOI 10.1090/tran/9694; arXiv:2411.11785.
