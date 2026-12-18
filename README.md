# Beacon × Finite Closure — Assurance Asset Optimality

[![Verify Lean proofs and synthetic experiments](https://github.com/GhostDriftTheory/beacon-assurance-optimality/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-assurance-optimality/actions/workflows/verify.yml)

**AI Assurance, Inc. / 株式会社AIアシュアランス**

**From repeated assurance work to reusable, independently verifiable assurance assets.**

What if the mathematical work of establishing assurance could be accumulated, rather than repeated each time an AI system, its evidence or its operating context changes?

This research establishes conditions under which an assurance provider can reuse previously qualified mathematical work, determine what additional evidence is necessary, or rebuild a proof when reuse is no longer justified. It treats the work of the *receiving assurance provider* as part of the optimization problem.

> **Reuse qualified mathematical work, not the authority of another assurance provider.**

Our research direction is to support the mathematical infrastructure through which audit firms, internal audit functions, risk professionals and other assurance providers can perform their own independent work. The aim is lower avoidable assurance workload **without weakening the required conclusion, the current evidence check or the responsible decision maker's authority**.

**32 explicit named Lean theorems · 1,331 synthetic request histories · 16,384 asset-applicability combinations · 7 tracked files.**

In a fixed synthetic four-request example, exact-context caching costs **62** model units and optimal envelope reuse costs **34** at the same justified verdicts. In a separate acquisition model, the optimal prospective cost changes from **22** to **7** when the recipient already independently qualified the relevant assets. These are different declared models, not measured savings; initial qualification is charged in the lifecycle example and sunk in the prospective comparison.

[Formal proofs](Optimality.lean) · [Executable research](research.py) · [Reproduce](#6-reproduce) · [日本語](#日本語)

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

## 6. Reproduce

This is a compact public research release, not a commercial implementation. Lean 4.19.0 and Python 3.10+ use no third-party Lean or Python packages. The upstream theorem source is retrieved at the fixed revision and verified by SHA-256; it is not copied into this repository.

With Elan and the pinned Lean toolchain installed, from this repository's root on Linux:

```sh
elan toolchain install leanprover/lean4:v4.19.0
bash run_all.sh
```

Alternatively, supply the verified upstream file locally, and optionally an absolute Lean executable path:

```sh
LEAN=/absolute/path/to/lean bash run_all.sh /path/to/AssuranceEconomics.lean
```

For the standalone Python experiments, with assertions enabled:

```sh
python3 research.py
python3 research.py --json /tmp/assurance-optimality-results.json
```

The full Lean run checks both the pinned foundation and the additional source, treating warnings as errors. The recorded local verification passed with:

```text
AXIOM AUDIT PASSED: 445 theorems; 797 safe project declarations.
OPTIMALITY AUDIT PASSED: 84 theorems; 163 safe declarations.
REGRESSIONS PASSED: exhaustive schedules, applicability and adaptive potentials
```

There are **32 explicit new named theorem declarations**; the audit count of 84 includes generated declarations and is not another count of independent research results. The audit rejects project logical axioms and transitive dependencies outside the three standard axioms `propext`, `Quot.sound` and `Classical.choice`. The numerical certificates are kernel-checked, not native-evaluation proof shortcuts. The [CI workflow](.github/workflows/verify.yml) repeats these checks on the actual committed source; the badge above indicates its current status.

Only seven tracked files are required: this README, [Optimality.lean](Optimality.lean), [research.py](research.py), [run_all.sh](run_all.sh), [lean-toolchain](lean-toolchain), [the workflow](.github/workflows/verify.yml) and [NOTICE](NOTICE). Synthetic results are regenerated on demand instead of storing large duplicate trace files.

### Related public work

- [Beacon × Finite Closure — Assurance Economics](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/9dd8e74818fb425d1136855ad167a919b9a6075f) — the **actual pinned imported source**, including observation economics, exact transport, four-valued assurance assets and responsibility continuity. See also the later [executable asset-lifecycle companion](https://github.com/GhostDriftTheory/beacon-finite-closure-economics/tree/main/examples/asset-lifecycle), a related validation direction.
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

**AIアシュアランスの実施だけでなく、独立した保証提供者自身が保証業務を行うための数理的技術基盤へ。** 本リポジトリは、そのための検証可能な研究成果です。

---

Copyright © 2026 AI Assurance, Inc. All rights reserved.

No copyright or patent license is granted beyond rights required by applicable law or GitHub's Terms of Service. The upstream repositories retain their respective rights statements and terms. See [NOTICE](NOTICE).
