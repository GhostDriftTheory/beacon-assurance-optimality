# Beacon × Finite Closure — Assurance Asset Optimality

[![Verify Lean proofs and synthetic experiments](https://github.com/GhostDriftTheory/beacon-assurance-optimality/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-assurance-optimality/actions/workflows/verify.yml)

**AI Assurance, Inc. / 株式会社AIアシュアランス**

**From repeated assurance work to reusable, independently verifiable assurance assets.**

What if the mathematical work of establishing assurance could be accumulated, rather than repeated each time an AI system, its evidence or its operating context changes?

This research establishes conditions under which an assurance provider can reuse previously qualified mathematical work, determine what additional evidence is necessary, or rebuild a proof when reuse is no longer justified. It treats the work of the *receiving assurance provider* as part of the optimization problem.

> **Reuse qualified mathematical work, not the authority of another assurance provider.**

Our research direction is to support the mathematical infrastructure through which audit firms, internal audit functions, risk professionals and other assurance providers can perform their own independent work. The aim is lower avoidable assurance workload **without weakening the required conclusion, the current evidence check or the responsible decision maker's authority**.

**32 original + 82 extension named Lean theorems · original exhaustive reference experiments + integrated comparative studies · 13 tracked files.**

In a fixed synthetic four-request example, exact-context caching costs **62** model units and optimal envelope reuse costs **34** at the same justified verdicts. In a separate acquisition model, the optimal prospective cost changes from **22** to **7** when the recipient already independently qualified the relevant assets. These are different declared models, not measured savings; initial qualification is charged in the lifecycle example and sunk in the prospective comparison.

[Original proofs](Optimality.lean) · [Lifecycle optimality](LifecycleOptimality.lean) · [Comparative evidence](#52-reproduced-comparative-evidence) · [Reproduce](#6-reproduce) · [日本語](#日本語)

## 1. Assurance as an accumulating mathematical asset

An assurance asset is not simply a cached PASS. It separates a mathematical claim established over a declared envelope from the question of whether that claim remains applicable to the current context.

```
                         Qualified assurance asset
                 (proof · criterion · model · valid envelope)
                                      |
                    Independent recipient qualification
                                      |
                    Current evidence / applicability gate
                    /                |                  \
                applicable     more evidence needed    invalidated
                    |                |                  |
                  reuse       observe / requalify       rebuild
                    \                |                  /
                          justified current verdict
                                      |
                        separate execution authority
```

The pinned foundation defines four distinct outcomes: **PASS**, **FAIL**, **HOLD** and **INCONSISTENT**. An established positive or negative result requires a nonempty current possibility set and coverage by its proved envelope; a HOLD requires current witnesses on both sides; an inconsistent possibility set is not a license to act.

For transfer between models, the declared world correspondence must preserve the relevant predicates (`ExactPort`). A recipient's qualification is specific to the asset and its accepted context: the formal identity includes the recipient, verifier version, criterion version, model version, scope and asset version. Even with a previously registered qualification, current applicability must still be established.

The mathematical result is precise: **given a sound qualification and current applicability, the asset and a sound independent direct judgment have the same verdict**; with an exact port, the result transports to the destination context. No execution follows merely from a stored receipt or a PASS. See `qualified_same_as_direct`, `qualified_transport_same_as_direct`, `receipt_isolation` and `no_execution_without_authority` in [Optimality.lean](Optimality.lean).

## 2. Optimal use, not unconditional reuse

The choice of which proof to construct today can affect the cost of tomorrow's assurance.

The new formalization proves a minimum-cost result for finite decision trees over an admissible action set. It also proves that equal feasible cost sets have equal optimal values, and an expanded feasible set cannot make the minimum worse. Infeasible paths are distinct from zero-cost successful paths. These are mathematical conditions, not claims of superiority over every optimizer.

### 2.1 A concrete four-request experiment

A single recipient needs to evaluate the same goal over the changing domains `{0}`, `{1}`, `{0,1}`, `{0}`. All four requests have the same justified positive verdict. A larger proved envelope costs more initially but can support the later requests.

| Strategy | Cost sequence | Total |
|---|---|---:|
| Construct and qualify anew each time | 18 + 18 + 22 + 18 | **76** |
| Exact-context cache with recipient qualification | 18 + 18 + 22 + 4 | **62** |
| Same expanded capabilities, greedy immediate-cost choice | 18 + 18 + 22 + 4 | **62** |
| Optimal envelope and lifecycle selection | 22 + 4 + 4 + 4 | **34** |

All numbers are synthetic model cost units. The fourth strategy constructs and qualifies the valid envelope `{0,1}` first, then pays for current checks and reuse on each subsequent request. The schedule is known in advance (offline planning); this is not a prediction of future client requests or actual financial savings.

For a support of size $k$, construction costs $6+2k$, new recipient qualification $5+2k$, transfer 1, and current applicability checking 2; reuse adds a guard cost of 1. The same experiment uses explicit proof construction, independent recipient qualification, transfer and current applicability costs. Exact-context caching is a capable baseline, not a forced full rebuild.

### 2.2 When the gain exists — and when it disappears

| Four-request scenario | Exact-context cache | Optimal asset use |
|---|---:|---:|
| Same context and recipient | 30 | 30 |
| Changing context; same recipient | 62 | 34 |
| Each request goes to a different recipient | 69 | 61 |
| Two recipients return to the service | 69 | 43 |
| Verifier version changes | 69 | 43 |
| Accepted scope changes | 69 | 43 |
| Criterion version changes every time | 76 | 76 |

The comparison matters because **the benefit is conditional on the assurance work that remains valid across changes, and on the cost of independent acceptance**. A method with the same admissible actions and costs can reach the same optimum. The research is not a claim that caching, dynamic programming or independent proof checking is unique to Beacon.

### 2.3 Exhaustive checks

The standard-library Python study uses a finite four-world model with exact bit-set semantics and a separately implemented set-based exhaustive reference optimizer.

| Check | Reproduced result |
|---|---:|
| Three-request histories from the 11 declared request types | 1,331 |
| Optimal values cross-checked against the reference (full and exact modes) | 2,662 / 2,662 |
| Histories in which expanded optimal use strictly improves on exact-context cache | 516 / 1,331 |
| Histories in which optimal planning strictly improves on same-capability greedy selection | 319 / 1,331 |
| Goal × current domain × asset support × verdict combinations | 16,384 |
| Accepted assets agreeing with the direct four-valued verdict | **558 / 558** |
| Incorrectly accepted verdicts in those combinations | **0** |

This is exhaustive over the specified finite test families, not over real-world assurance engagements. The Python study is a separate executable reference; its entire implementation has not been proved equivalent to Lean. Missing source availability is modeled as infeasibility, not as an assurance verdict.

## 3. The key mathematical result: assets change what is worth observing

A reusable assurance asset can change not only the cost of making a decision, but **the optimal information to acquire**.

The following exact finite acquisition problem requires a determinate, correct answer in each of four equally likely worlds. An individual bit can be observed for 2 units; the parity relation can be observed directly for 3 units. The same observation options are available in all three stock conditions. Terminal costs account for constructing or reusing the proof and recipient qualification.

| Assets present at the beginning | Optimal information to acquire | Minimum expected cost from that point |
|---|---|---:|
| None | Both individual bits, then construct and qualify | **22** |
| Producer holds proven broad assets (recipient not yet qualified) | Parity relation, then recipient qualification and reuse | **16** |
| Recipient has already qualified those assets | Parity relation, then current check and reuse | **7** |

Lean checks local lower-bound inequalities over every one of the 16 belief masks and all declared probes, proves by induction a lower bound for **every finite correct adaptive policy tree** in this model, and verifies a policy attaining each bound. The integer numerators 88, 64 and 28 are divided by the common four-world mass. Python independently enumerates the finite policy alternatives and checks the 45 nonempty belief/stock optima.

The assets and earlier recipient qualifications are given starting conditions: sunk construction and qualification costs are **not** included in these three prospective values. They are included when reasoning about the entire lifecycle in the next section. These are exact optima under assigned costs, not observed savings.

See `Adaptive.adaptive_lower`, `Adaptive.root_optimum_0` … `root_optimum_2` and the three attainment theorems.

## 4. What the Beacon × Finite Closure mathematics contributes

The lifecycle optimizer is general. The Beacon-specific connection concerns the mathematical conditions that make some information and proof work safely avoidable.

The public [Assurance Economics foundation](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/9dd8e74818fb425d1136855ad167a919b9a6075f) proves a trajectory invariant for its declared rational dynamics. Its residual is bounded by

$$
0\le r\le R=\frac{8406}{29393}.
$$

An observation of the current input code with rational error bounded by $1/3$ lies in the interval $[k-1/3,\ k+R+1/3]$. Adjacent code intervals have the strictly positive gap

$$
1-R-\frac{2}{3}=\frac{4175}{88179}>0.
$$

**One qualified coarse observation therefore suffices to recover the current code and both declared threshold decisions**, for every finite trajectory covered by the source theorem. The new theorem `beacon_current_two_thresholds` connects this property to the assurance requirements; `adjacent_band_disjoint_iff` gives the sharp adjacent-band separation condition on a common integer grid, expressed after normalization as $R+2e<1$.

This is an exact boundary for the declared interval enclosure, not a claim that every enclosed residual is reachable, a measured sensor tolerance, or a performance claim for arbitrary AI systems. The relevant physical and evidential correspondence must be established for a target domain.

This separation is central to the research:

- **General optimization:** choose the least-cost feasible work, with correct quality conditions.
- **Beacon-derived assurance:** establish concrete mathematical observation, validity and preservation conditions that can justify changing the feasible work itself.
- **Independent reception:** prove the received asset remains valid for the actual goal, evidence and declared context.

The economic value of the composition depends on the cost of realizing those mathematical capabilities. An equivalent method given the same capabilities and costs has the same optimum.

## 5. Economics that includes both sides of assurance

For a reusable asset, let $n$ be total uses and $r$ the number of independent recipients; $D$ and $V$ the per-use direct construction and independent verification costs; $P$ the initial asset construction cost; $Q$ the qualification cost for each new recipient; $S$, $F$ and $\delta$ the additional setup, failure and per-use costs in a homogeneous model.

The formal break-even criterion is

$$
n(D+V-\delta)>P+rQ+S+F.
$$

The full accounting also admits signed cost differences and maintenance. If each recipient uses an asset once, adding recipients cannot by itself amortize fixed costs when first qualification consumes their entire marginal benefit. A failed attempt can incur additional review and rebuilding costs; `uncertain_attempt` accounts for that trade-off rather than assuming reuse always succeeds.

**No free transfer of authority or guarantee is assumed.** The value of reusable work has to survive independent qualification and the ongoing conditions of use.

This gives a technology provider and an assurance provider a common framework for evaluating adoption, without claiming that a particular pricing plan, revenue level, cost reduction or market adoption has been demonstrated.

### Implications for assurance practice

| Potential user | Technical role of the research |
|---|---|
| Audit firms and internal audit functions | Re-examine mathematical claims against current evidence and applicability, retaining their own assurance judgment. |
| Risk management and insurance professionals | Evaluate explicitly scoped evidence and changes to those conditions, under their own risk and underwriting criteria. |
| Systems integrators and AI providers | Integrate a separable verification layer and reusable evidence/proof contracts rather than replace existing AI systems. |

The [IIA Artificial Intelligence Assurance Framework](https://www.theiia.org/en/content/artificial-intelligence/tools/assurance-framework/) provides relevant industry context for independent assurance, evidence and re-evaluation. This work is not an IIA endorsement, professional-standard compliance determination, audit opinion or certification.

## 5.1 Fixed-objective lifecycle optimality

The extension [LifecycleOptimality.lean](LifecycleOptimality.lean) uses the fixed-objective semantics in [Assurance Economics](https://github.com/GhostDriftTheory/beacon-finite-closure-economics). It asks how the maturity of assurance assets changes **the feasible system designs, investment, operation and change-response costs**, not how to choose or design the assurance objective.

- A positive asset establishes a qualified evidence envelope; a negative asset establishes when an observation or assurance task is unnecessary for a supplied signature. Both must be currently applicable. Neither is a licence to omit a mandatory requirement.
- Minimize installation, migration, operation, observation, proof construction, independent qualification, retention, revalidation and responsibility-ledger costs over legal policies. Separate per-period resource caps from total cost, and charge formation expenditure rather than treating all assets as prepaid.
- An externally supplied schedule fixes the goal function, scope, mandatory obligations, version and authorization context. Design branches must follow that same schedule; only external events may advance an external branch. Unresolved responsibility is not erased by a change. An infeasible policy or contradictory evidence is not a successful assurance result.

The structural certificate `FixedProblem` combines `GameFollows` and `GameAligned`. Theorems `same_external_history_same_contracts`, `fixed_value_exact`, `fixed_infeasible` and `fixed_policy_mandatory_verdict` connect noninterference, minimum worst-case cost, infeasibility and the mandatory four-valued judgment. A kernel-checked counterexample rejects a cost-1 branch with a different scope or meaning; the fixed-contract fixture has optimum 5. A cheaper admissible design under the *same* contract remains allowed. Wrong versions or authorization, premature termination and treating external change as an optimizer choice are rejected. External authority and the validity of the supplied semantics are assumptions, not automatically created or discovered.

Earlier finite-tree results cover resource-constrained nonanticipating design/operation, exact policy cost, lexicographic waste elimination, and sufficient conditions for positive net value. The online predecessor and invariant-region results establish continued feasible response for all declared events if the region is invariant; they do not guarantee feasibility under arbitrary unknown future changes. Zero-cost redundant work is handled by a tie-break rather than a spurious economic gain.

### 5.2 Reproduced comparative evidence

The [supplemental study](experiments/goal_resolution.py) integrates three independent research modules and one [record of reproducible results](experiments/results.json). Every table below is a finite synthetic model; not an empirical acquisition, labour, sensor or monetary saving.

| Research question | Executed comparison | Result |
|---|---|---|
| Complementarity of qualified positive and negative assets | 75 scenarios × 4 asset-capability conditions; integer DP vs independently generated MILP | 300 matching optimum checks, 1,356 epoch replays. In the 64-case sweep, joint assets strictly beat either single asset in 36 cases; interaction is not always strict. |
| Maturity expands feasible system designs | Nonanticipating DP vs scenario-tree MILP; 20 additional settings | 170 solver matches; 336 semantic checks. Inherited maturity strictly reduces cost in 8 settings, newly enables feasibility in 7, ties in 4 and both are infeasible in 1. Newly prepaid asset formation strictly saves in **0** settings of that sweep. |
| Formation and lifetime cost | Separate prior and next project under fixed requirements | Ordinary 15+27=42; formation 19+14=33. Additional transfer cost must be below 9 for strict saving. Includes incremental earlier formation expenditure. |
| Purpose preservation over repeated events | Finite predecessor elimination with stable scope vs unrecoverable evidence withdrawal | 17→5→3→3 viable states vs 17→0→0. Failure to recover is explicit; inherited proof cannot substitute for missing current evidence. |
| Fidelity of a supplied objective vs a mismatched proxy | 20 finite supports × 2 externally declared signatures; exact adaptive policy / independent MILP | 522 solver checks, 2,268 numerical contexts, 960 sensitivity comparisons. No automatic target construction. |

A fixed authorized alternative need not be a business failure; a protection violation or unauthorized alternative cannot be reclassified as success. Whether equivalence is allowed is an input requirement. For the permission-and-protection signature, the following modes all face the same supplied evaluation semantics. The sound proxy-guard mode preserves safety but may be unable to settle a required conclusion; direct signature assessment does not require separate proxy resolution where that proxy is not itself an obligation.

| Mode | Correctly resolved (of 236) | HOLD | Wrong final reports | Total model cost |
|---|---:|---:|---:|---:|
| Unguarded proxy (diagnostic, not a sound competitor) | 195 | 0 | 41 | 2,458 |
| Sound proxy guard | 195 | 41 | 0 | 2,543 |
| Independent joint assessment of signature and proxy | 236 | 0 | 0 | 2,089 |
| Direct assessment of fixed signature | 236 | 0 | 0 | 1,987 |

For the fixed detailed signature the corresponding direct cost is 1,996, with 236 resolved. Compared with the sound proxy guard, each signature has 15/20 settings with strict simultaneous gains (14/20 after one unit of extra resolution overhead per world). A required proxy remains mandatory if independently required by law or contract. The joint comparator resolves all worlds, too. Lower HOLD cost, larger extra qualification/semantic-validation cost, or a proxy that is already aligned can erase the economic advantage; equal capabilities and the same constraints give equal optimal values. This is a result about **faithfulness to a supplied target**, not a ranking or optimization of target candidates.

### 5.3 Integrated change-response trace

The new seven-period test fixes one external contract schedule before optimization, including an externally supplied requirement change. It exercises acquisition, qualification, retention, evidence withdrawal, re-observation, requalification and contradictory evidence. Across the four asset-retention ablations, all methods produce six certified periods and one safe INCONSISTENT stop; the latter is not counted as a success.

| Asset retention capability | Total model cost |
|---|---:|
| Fresh direct assessment | 68 |
| Positive assets | 65 |
| Negative assets | 61 |
| Both | 55 |

Twelve independent DP/MILP comparisons agree, including high-retention-price and tight-withdrawal-budget counterexamples. In the former all methods cost 68; in the latter all are infeasible. Eight deliberate mutations are rejected, including goal rewriting, stale assets, loss of an outstanding duty, cost fabrication, acceptance of contradiction and unqualified responsibility discharge. The test is one declared trace, not a proof about every environment. The separate formal and computational models share the fixed-contract discipline but no full Python-to-Lean refinement theorem is claimed.

The same external schedule was also tested under a separate equipment-cost condition: three fixed architecture candidates with declared installation, switching, running and supported observations; all period caps are 35 to accommodate those additional costs. The goal, evidence, obligations and protection conditions are unchanged.

| Asset retention capability | Assurance cost | Equipment cost | Total |
|---|---:|---:|---:|
| Fresh direct assessment | 71 | 18 | 89 |
| Positive assets | 66 | 16 | 82 |
| Negative assets | 61 | 18 | 79 |
| Both | 55 | 16 | 71 |

All four again yield six certified periods and one safe stop. After withdrawal, the direct and negative-only plans keep the complete equipment, while positive and joint plans can switch to a selective configuration after requalification. This example demonstrates that qualified stock can affect the *optimal installed design and running cost*, not only assurance expense. Twelve further DP/MILP checks agree, and the independently generated MILP path is replayed. At high retention prices all cost 89, and a withdrawal-period cap of 12 makes all infeasible. The checker rejects an uninstalled probe, fabricated installation cost and a design branch that rewrites the goal. The equipment and prices are declared toy inputs, not learned or recommended designs for real systems.

### 5.4 Fair comparison with established methods

The independent comparators include exact rational trajectory enumeration, interval propagation, exhaustive unpruned menu enumeration, adaptive dynamic programming, and independently generated mixed-integer linear programs implemented with SciPy/HiGHS. A MILP match requires optimal solver status and agreement with the integer DP optimum; numerical optimization is not a kernel proof. Equal-capability methods are not claimed to be inferior. The original exact-cache and same-capability greedy comparisons also remain above.

The research builds on established work: [Blackwell (1953), comparison of experiments](https://doi.org/10.1214/aoms/1177729032); [Howard (1966), information value](https://doi.org/10.1109/TSSC.1966.300074); [Manheim and Garrabrant (2018), proxy/Goodhart failures](https://arxiv.org/abs/1803.04585); [de Kleer (1986), assumption-based TMS](https://doi.org/10.1016/0004-3702(86)90080-9); [Feng et al. (2025), adaptive shielding](https://doi.org/10.1145/3720450); and [Shapiro et al., multistage stochastic programming](https://doi.org/10.1137/1.9780898718751.ch3). These are conceptual connections, not claims that those authors' implementations or commercial products were benchmarked. The contribution investigated here is the integration of current evidence, sufficient observation, positive/negative qualified assets, fixed-objective policy constraints, and lifecycle cost; neither generic optimization nor information-value principles are claimed to be exclusive.

## 6. Reproduce

This is a compact research release, not a commercial implementation. The original study requires Lean 4.19.0 and Python 3.10+ with standard libraries only. The supplemental experiments were verified with Python 3.12.16 and the separately pinned NumPy/SciPy versions. No third-party Lean package is needed.

From the repository root on Linux, install the Lean toolchain and isolated research dependencies:

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 -m venv /tmp/beacon-research-env
source /tmp/beacon-research-env/bin/activate
python3 -m pip install -r requirements-research.txt
```

For full verification with local verified upstream sources, supply both files:

```sh
LEAN="$(elan which lean)" bash run_all.sh /path/to/AssuranceEconomics.lean /path/to/AssuranceSemantics.lean
```

For full verification directly from the published upstream repository, use `bash run_all.sh`. It downloads both exact sources from [the fixed Assurance Economics revision](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/37cb186679ae952c88bab2ca5b279861fc9f8664) (`37cb186679ae952c88bab2ca5b279861fc9f8664`) and verifies both SHA-256 digests before compiling. CI uses the same immutable pin in `run_all.sh`; no repository variable or mutable upstream branch reference is required.

The original historical verification remains available: `bash run_all.sh --legacy` uses the old fixed upstream revision, and `bash run_all.sh /path/to/AssuranceEconomics.lean` uses a verified local source (legacy-only). Neither verifies the extension. Standalone Python checks:

```sh
python3 -B research.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B experiments/goal_resolution.py --verify
```

The full verification treats Lean warnings as errors. The local verification markers are:

```text
AXIOM AUDIT PASSED: 445 theorems; 797 safe project declarations.
OPTIMALITY AUDIT PASSED: 84 theorems; 163 safe declarations.
SEMANTICS AUDIT PASSED: 209 theorems; 389 safe declarations.
LIFECYCLE EXTENSION AUDIT PASSED: 278 local theorems; 528 local safe declarations; 487 combined theorems; 917 combined safe declarations.
REGRESSIONS PASSED: exhaustive schedules, applicability and adaptive potentials
All supplemental experiments reproduced byte-for-byte.
```

The 82 named extension theorems comprise 60 carried research theorems and 22 additional integration theorems. The combined extension audit includes the 209 semantics theorems; generated declarations are not independent research findings. Audits reject project logical axioms and dependencies beyond `propext`, `Quot.sound`, `Classical.choice`. Numerical proof certificates are kernel-checked. The [CI workflow](.github/workflows/verify.yml) runs the same full checks; the badge represents the published branch.

The 13 tracked files retain the original seven and add just the lifecycle proof, three experiment modules, one consolidated results record and one dependency list. No upstream theorem source is copied into this repository. The supplemental verifier recomputes the consolidated JSON without overwriting it. Logs, caches and duplicate results are excluded.

### Related public work

- [Beacon × Finite Closure — Assurance Economics (fixed full verification revision)](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/37cb186679ae952c88bab2ca5b279861fc9f8664) — the pinned foundation and fixed-objective semantics extension, including observation economics, exact transport, four-valued assurance assets and responsibility continuity. See also the [executable asset-lifecycle companion](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/37cb186679ae952c88bab2ca5b279861fc9f8664/examples/asset-lifecycle). The historical [legacy-only revision](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/9dd8e74818fb425d1136855ad167a919b9a6075f) remains available through `bash run_all.sh --legacy`.
- [Beacon × Finite Closure — Mathematical Foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations) — numerical assurance and finite closure.
- [Responsibility OS Foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations) — responsibility lineage and continuity.
- [Gray-Zone Assurance](https://github.com/GhostDriftTheory/beacon-gray-zone-assurance) — accounting-related assurance application research.

The last three are related research directions, not additional build dependencies or empirical results of this repository.

### Scope

The proof covers the declared finite decisions and costs, qualified asset semantics, scope-bound recipient identity, the particular adaptive observation model and the pinned numerical recurrence. Registry soundness, source authenticity, current evidence, actual authorization, professionally independent judgment and legal responsibility require establishment outside the model. A PASS does not authorize execution or discharge a previous obligation.

The research does not establish the complete formal equivalence of Python with Lean, empirical labour savings, general solver superiority or exclusive technical capability. The ability to verify the conditions under which work can safely be avoided — and to detect cases in which it cannot — is the contribution.

## 日本語

**保証を繰り返す業務から、独立して検証できる保証資産を蓄積し活用する業務へ。**

本研究は、監査法人や内部監査部門などが、自らの保証判断を維持したまま数理的な保証業務を行うための基盤を目指すものです。保証資産の適用範囲・現在の証拠・受領側の独立した資格確認を区別し、証明の新規構築、再利用、追加観測、再資格確認の費用を最適化する数理を構築しています。

4世界の合成実験では、保証文脈が変化する4回の要求で、毎回新規構築76、同一文脈キャッシュ62、適用範囲を考慮した最適運用34となりました。一方、基準が毎回変われば全方式76となり、再利用が有利でない条件も明示しています。さらに、保証資産が期首に存在するか、受領側でも独立確認済みかに応じて、最適な観測の選択自体が変化する例について、任意の有限適応観測方策の下界と達成をLeanで証明しました。費用はすべて宣言した合成モデルの単位であり、実測された監査工数・金額ではありません。

Beacon × 有限閉包の公開数理に接続しているのは、保証したい結論から必要な観測精度と保存すべき区別を導き、現在の適用条件を証明する部分です。一般的な最適化との区別も明確にしています。

追加研究では、外部承認済みの保証目標・必須制約・意味・版を固定したまま、正負資産の形成、維持、再資格、設計、投資・運用・変更対応を最適化します。同じ外生履歴ならどの合法政策でも同じ契約を用いることを形式証明し、安価な別目標への切替を拒否します。保証目標自体の生成・選定・変更は対象外です。

合成実験では、成熟資産の引継ぎが新たに実行可能となる条件、形成費込み42→33の例、目的の正確な意味に即した判定による195/236→236/236の確定と2543→1987の費用変化を示しました。また証拠撤回・再資格・外部要求変更を含む7期では、同じ6認定と1矛盾停止で68→55となります。同じ外部事象列で設備設置・切替・稼働費を加えた別条件では、設備費18→16、総費89→71となり、撤回後の設備選択も変わりました。高維持費や資源不足で利益・継続可能性が失われる反例も残しています。同等能力の一般最適化は同じ最適値を得るため、排他的優位・実測ROIではありません。

**AIアシュアランスの実施だけでなく、独立した保証提供者自身が保証業務を行うための数理的技術基盤へ。** 本リポジトリは、そのための検証可能な研究成果です。

---

Copyright © 2026 AI Assurance, Inc. All rights reserved.

No copyright or patent license is granted beyond rights required by applicable law or GitHub's Terms of Service. The upstream repositories retain their respective rights statements and terms. See [NOTICE](NOTICE).
