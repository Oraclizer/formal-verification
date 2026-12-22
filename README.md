<div align="center">
  <picture>
    <source media="(max-width: 505px), (min-width: 768px) and (max-width: 801px)" srcset="docs/assets/formal-verification-banner-mobile.svg">
    <source media="(max-width: 1121px)" srcset="docs/assets/formal-verification-banner-medium.svg">
    <img src="docs/assets/formal-verification-banner.svg" alt="Oraclizer Formal Verification artifacts in Isabelle/HOL" width="860">
  </picture>

  <p><strong>Machine-checked model-level foundations for cross-domain state preservation, regulatory action composition, authenticated message execution and evidence-qualified settlement, plus an independent protected-behavior obstruction companion and conditional models of the Oracle Interoperability Protocol prototype.</strong></p>

  [![Proofs](https://github.com/Oraclizer/formal-verification/actions/workflows/proofs.yml/badge.svg?branch=main&event=push)](https://github.com/Oraclizer/formal-verification/actions/workflows/proofs.yml)
  [![Repository health](https://github.com/Oraclizer/formal-verification/actions/workflows/repository-health.yml/badge.svg)](https://github.com/Oraclizer/formal-verification/actions/workflows/repository-health.yml)
  [![External dependencies](https://github.com/Oraclizer/formal-verification/actions/workflows/external-dependencies.yml/badge.svg)](https://github.com/Oraclizer/formal-verification/actions/workflows/external-dependencies.yml)
  [![arXiv](https://img.shields.io/badge/arXiv-2604.03844-b31b1b.svg)](https://arxiv.org/abs/2604.03844)
  [![Software Heritage](https://archive.softwareheritage.org/badge/origin/https://github.com/Oraclizer/formal-verification/)](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/Oraclizer/formal-verification)
  [![License](https://img.shields.io/github/license/Oraclizer/formal-verification?color=0b5cad)](LICENSE)

  [Proof scope](#verified-model-level-results) |
  [Artifacts](#formal-artifact-catalog) |
  [Architecture](#theory-architecture) |
  [Build](#reproduce-the-proofs) |
  [Mapping](FORMAL_MODEL_MAPPING.md)
</div>

> **Mechanized assurance.** The repository registers seven artifact sessions
> and the OIP prototype namespace. CDSP, RAC, Cross-Chain Message Integrity,
> Preemptive Lock Correctness, Evidence Atomic Binding and Evidence Binding
> Composition form a dependency chain.
> `Protected_Behavior_Obstructions` is an
> independent HOL companion to an external Lean development: its rows are
> graded `PARTIAL`, never `SAME` (both grades are defined in
> [`Protected_Behavior_Obstructions/CROSS_PROVER_MAPPING.md`](Protected_Behavior_Obstructions/CROSS_PROVER_MAPPING.md)).
> The seven sessions in the result table have `sorry`/`oops`-free theories and
> reproducibly check under Isabelle2025-2 with the declared AFP dependency.
> Claims are model-level and bounded by the assumptions recorded here. The
> Oraclizer product mapping remains in
> [`FORMAL_MODEL_MAPPING.md`](FORMAL_MODEL_MAPPING.md); the independent
> companion's exact boundary is folder-local. The
> [OIP prototype namespace](Oracle_Interoperability_Protocol/README.md) adds
> conditional HOL models, manual Rust source correspondence and bounded
> executable wire comparisons under its own stated scope. Its model artifacts
> are bound to the
> [OIP v0.6.2 release](https://github.com/Oraclizer/oip-spec/releases/tag/v0.6.2).

## Repository maintenance status

This is a **production-maintained public research repository**. The
designation covers repository operations: reviewable changes, reproducible
proof and document builds, session-scoped releases, integrity manifests,
automated public-surface checks, security reporting, and change governance.
It does not designate any artifact as a production implementation,
deployment, audit, legal opinion, or model-to-code refinement.

## Formal artifact catalog

This catalog lists the formal-verification artifacts in this
repository. The seven established rows are independently buildable Isabelle
sessions and separate review and release units. The OIP prototype row groups
nine base sessions and the v0.6.1 and v0.6.2 extension sessions in one
namespace. **Source** opens the authoritative session
`ROOT`; **PDF** is the session-named reading copy; and **Manifest** records the
source and PDF hashes together with the document-build identity. A **Source
manifest** records the artifact's tracked source inputs; the OIP manifest
covers ROOT and its theories.

| Artifact | Role | Verification focus | Entry points |
| --- | --- | --- | --- |
| **CDSP** | Foundation | Preservation morphisms, priority and conditional progress, authenticated views, guarded convergence, and the synchronization-degree hierarchy | [Source](Cross_Domain_State_Preservation/ROOT) · [PDF](Cross_Domain_State_Preservation/release/Cross_Domain_State_Preservation.pdf) · [Manifest](Cross_Domain_State_Preservation/release/manifest.json) |
| **RAC** | Extension | Regulatory outcomes, pair commutativity, provenance, transfer gates, traces, atomic queues, and finite normal forms | [Source](Regulatory_Action_Composition/ROOT) · [PDF](Regulatory_Action_Composition/release/Regulatory_Action_Composition.pdf) · [Manifest](Regulatory_Action_Composition/release/manifest.json) |
| **Cross-Chain Message Integrity** | Extension | Authenticated source binding, destination-credit uniqueness, checked representations and regulatory consumers | [Source](Cross_Chain_Message_Integrity/ROOT) · [Scope and build](Cross_Chain_Message_Integrity/README.md) · [Claims](Cross_Chain_Message_Integrity/claims.json) · [Source manifest](Cross_Chain_Message_Integrity/source-manifest.json) |
| **Preemptive Lock Correctness** | Extension | Asset reservations, source/destination once, evidence-based release, rooted funding, timeout boundaries and journal recovery | [Source](Preemptive_Lock_Correctness/ROOT) · [Scope and build](Preemptive_Lock_Correctness/README.md) · [Claims](Preemptive_Lock_Correctness/claims.json) · [Source manifest](Preemptive_Lock_Correctness/source-manifest.json) |
| **Evidence Atomic Binding** | Extension | Source-qualified terminal records, guarded financial/regulatory effects, completed observations and checked recovery | [Source](Evidence_Atomic_Binding/ROOT) · [Scope and build](Evidence_Atomic_Binding/README.md) · [Claims](Evidence_Atomic_Binding/claims.json) · [Source manifest](Evidence_Atomic_Binding/source-manifest.json) |
| **Evidence Binding Composition** | Extension | Finite allocation characterization, actual source-to-call execution, historical projection and recovery of completed decisions | [Source](Evidence_Binding_Composition/ROOT) · [Scope and build](Evidence_Binding_Composition/README.md) · [Claims](Evidence_Binding_Composition/claims.json) · [Source manifest](Evidence_Binding_Composition/source-manifest.json) |
| **Authorized selective rollback** | Extension | Current authority, journal-scoped restoration and terminal observations | [Scope and build](REOS_Rollback/README.md) · [Source](REOS_Rollback/ROOT) |
| **Open regulatory scheduler** | Extension | Exact request receipts, scoped rollback and conditional progress under regulatory priority | [Scope and build](REOS_Scheduler/README.md) · [Scoped service](REOS_Scheduler/scoped/README.md) · [Source](REOS_Scheduler/ROOT) |
| **Dynamic operational state preservation** | Extension | Synchronization degrees, metered promotion, current journal replay and dynamic replica repair | [Scope and build](Dynamic_Operational_State_Preservation/README.md) · [Source](Dynamic_Operational_State_Preservation/ROOT) |
| **Protected Behavior Obstructions** | Partial companion | Set/profile consequences, explicit stochastic assumptions, set-level morphism laws, preorder facts, and bounded controls | [Source](Protected_Behavior_Obstructions/ROOT) · [Scope](Protected_Behavior_Obstructions/README.md) · [Cross-prover map](Protected_Behavior_Obstructions/CROSS_PROVER_MAPPING.md) · PDF/manifest not produced (`document = false`) |
| **OIP prototype** | Extension | Conditional HOL models, manually maintained Rust source correspondence and bounded typed-wire, sender/client and raw THRESHOLD packet comparisons | [Source](Oracle_Interoperability_Protocol/ROOT) · [Scope](Oracle_Interoperability_Protocol/README.md) · [Reproduction](Oracle_Interoperability_Protocol/REPRODUCING.md) · [Source manifest](Oracle_Interoperability_Protocol/source-manifest.json) |

**Role taxonomy**

- **Foundation:** introduces reusable formal definitions and base laws.
- **Extension:** imports a repository session to establish an additional
  checked result set.
- **Bridge:** proves a correspondence with an external model or formalization.
- **Application:** instantiates a formal model for a bounded domain case.

The role classifies an artifact's primary formal relationship, not its
maturity, publication venue, or acceptance state. CDSP is the reusable
foundation; RAC is an extension because it imports CDSP's
`Regulatory_Instance`. RAC does not import or extend `ADS_Functor`.
Cross-Chain Message Integrity extends RAC and consumes its transfer gate and
CDSP completed regulatory synchronization. Its document is reproducible from
source; no generated PDF is tracked for this session. Preemptive Lock Correctness
extends that session with source control, reservations and financial settlement.
Its technical companion is likewise reproducible from source. Evidence Atomic
Binding extends reservation correctness with separate source and terminal
authority, actual source/parent accounting, completed current and historical
responses, and guarded recovery. Its technical guide is built from the
session document sources; no generated PDF is tracked. Evidence Binding
Composition extends that session with finite allocation through its actual
consumers and preservation of modeled replies through historical projection
and recovery. Its technical proof document also builds from source.

An earlier version of CDSP was submitted to the Archive of Formal Proofs on
2026-03-25 but was not accepted as an AFP entry. None of these sessions is an
AFP entry. Repository publication, preprint publication,
submission, review, and acceptance are separate states.

## Verified model-level results

| Session | Representative results | Essential boundary |
| --- | --- | --- |
| CDSP: state preservation | `regulatory_homomorphism`, `valid_state_preservation`, `sequential_preservation` | Atomic finite-domain model |
| CDSP: priority and progress | unique maximum selection, `starvation_bound`, closed-count completion | Injective priorities and deterministic in-roster fairness assumptions |
| CDSP: composition and convergence | guarded safety and existential bounded run to validity | Recovery uses Hilbert choice and is not executable |
| CDSP: authenticated functor | identity/composition/associativity, merge and blinding soundness, Canton tree instance | Model-level authenticated views, not protocol traces |
| CDSP: degree hierarchy | natural transformations, capability-sensitive reconciliation, under-provisioning counterexample | Degree means coupling breadth, not operational S0-S3 semantics |
| RAC: action algebra | all 21 distinct-label pairs classified as 12 commuting and 9 noncommuting, with witnesses | Concrete five-state, seven-label machine |
| RAC: outcomes and traces | applied/rejected/operational-failure separation, trace and unrelated-asset frame properties | No authorization, replay, or concurrency model |
| RAC: atomic queues and normal forms | completed-step validity and consistency; exactly 60 reachable transformation vectors | Atomic completed steps, not partial propagation or rollback |
| Cross-chain message integrity | Full payload binding, source-key credit bound, exact local-marker criterion, normal/bypass equivalence, contextual summary iff and concrete consumers | External source/crypto/current-context assumptions; no full financial recovery or runtime refinement |
| Preemptive lock correctness | Complete-footprint ownership, stale-version protection, source/credit/return uniqueness, exclusive settlement, source-pool conservation and rooted continuation/recovery | Atomic local commits, stable-source/current-context assumptions; conditional cleanup bounds, no runtime refinement or distributed observational atomicity |
| Evidence atomic binding | Immutable terminal cores, source/credit/return exclusion and allocation, actual callback response provenance, fresh-call revision order, product words and current-source recovery | Conditional source, authority and durability contracts; no whole-runtime refinement, all-API linearizability or unconditional termination |
| Evidence binding composition | Finite allocation iff with supplied current contexts; actual source and fresh completed calls; historical projection over finite call words; recovery and financial/regulatory applications | Credited distinct roots and finite holders; current policy and durable-source obligations; no arbitrary fixed-policy realization, global minimal representation or implementation refinement |
| Authorized selective rollback | Authorized cell restoration, stable terminal effects and exact case-local accounting | Verified authority and finality evidence at the transition boundary |
| Open regulatory scheduler | Exact admitted-packet receipts, rollback dispatch and fixed-case escalation bounds | Conditional progress under finite executed interference and recurring honest turns |
| Protected behavior obstructions | nested profile algebra, assumption-transparent T2/T3/T4/T5 consequences, set-level morphism laws, preorder facts, and direct finite witnesses | `PARTIAL`; no kernel-derived first-hit law, scheduler correspondence, quantitative pushforward, or `SAME` credit |

Every row is shorthand. The Oraclizer theorem-to-target map, assumptions, open
obligations, and proposed implementation correspondences are in
[`FORMAL_MODEL_MAPPING.md`](FORMAL_MODEL_MAPPING.md). The independent
protected-obstruction companion has no product target; its detailed
correspondence is in
[`Protected_Behavior_Obstructions/CROSS_PROVER_MAPPING.md`](Protected_Behavior_Obstructions/CROSS_PROVER_MAPPING.md).

The composition [source guide](Evidence_Binding_Composition/README.md#source-guide)
links the allocation, call and recovery theorems to their controls. Equal pooled
balances can produce different fresh completed funding replies; a nonempty
even-amount policy can block an arithmetically admissible target; and successful
reorderings can remain distinguishable through raw journals. Its
[model boundary](Evidence_Binding_Composition/MODEL_BOUNDARY.md) states the
consumer classes and separates those results from deployed behavior.

The OIP prototype has a separate [model and source boundary](Oracle_Interoperability_Protocol/README.md).
Its consumers compare the selected typed-wire, sender/client and raw THRESHOLD
packet cases; these comparisons do not establish a verified compiler,
universal Rust/Go refinement or a production Witness/storage deployment.

## Theory architecture

### Registered session dependencies

<div align="center">
  <picture>
    <source media="(max-width: 505px), (min-width: 768px) and (max-width: 801px)" srcset="docs/assets/session-architecture-mobile.svg">
    <source media="(max-width: 1121px)" srcset="docs/assets/session-architecture-medium.svg">
    <img src="docs/assets/session-architecture.svg" alt="Sessions drawn as stations on lines: the six-session chain on Isabelle/HOL, the independent companion, and the OIP prototype line leaving Evidence Atomic Binding, with OIP extensions and regulatory execution sessions shown as squares." width="900">
  </picture>
</div>

Each line runs from a session to the sessions that import it. The chart in the
same figure groups OIP extensions and regulatory execution sessions by purpose.
The OIP extensions build on the core OIP sessions except four negotiation-model
sessions in the wire group, which import Isabelle/HOL only and join the product
model through a bridge session; they are drawn as outlines. For exact
dependencies, see the [full Mermaid graph](docs/assets/session-architecture.mmd)
and the [OIP session declarations](Oracle_Interoperability_Protocol/ROOT).
The independent companion has no dependency on the six-session chain. The
auxiliary [composition audit](Evidence_Binding_Composition/Audit/README.md) is
a separate verification session.

### CDSP and RAC foundation imports

<div align="center">
  <picture>
    <source media="(max-width: 505px), (min-width: 768px) and (max-width: 801px)" srcset="docs/assets/theory-architecture-mobile.svg">
    <source media="(max-width: 1121px)" srcset="docs/assets/theory-architecture-medium.svg">
    <img src="docs/assets/theory-architecture.svg" alt="Direct theory imports in the CDSP and RAC foundation. Lines run down from each theory to the theories that import it. Standard Isabelle libraries are omitted; ADS_Functor imports are grouped by AFP session." width="900">
  </picture>
</div>

The CDSP session depends on `HOL-Library`, `HOL-Eisbach`, and the AFP session
`ADS_Functor`. RAC extends the built CDSP session and imports its regulatory
instance explicitly. `Protected_Behavior_Obstructions` extends `HOL`
independently and imports neither CDSP nor RAC. The diagram displays the
CDSP/RAC foundation. Cross-Chain Message Integrity adds a child of RAC: typed
source certificates and a local-once kernel feed execution, transport, checked
summaries, concrete consumers and semantic boundary tests. Preemptive Lock
Correctness adds a further child: reservations and worker leases feed source
control, evidence-based settlement, rooted funding and complete-journal recovery.
Evidence Atomic Binding adds controlled source outcomes, terminal records and
guarded consumers, then connects actual callback executions to completed
responses and independent financial/regulatory observations. Evidence Binding
Composition adds finite allocation, historical-state projection and actual
call/recovery applications without changing those parent operations.

The foundation view shows direct imports, with AFP theories grouped under
their session and standard Isabelle library imports omitted. Wide windows
show them as a layered graph; narrower windows show the same imports as arcs
between theories listed in import order. Regenerate the Mermaid sources with
`python scripts/render-architecture.py`;
`node scripts/verify-repository-health.mjs` checks that the Mermaid sources and
every version of both diagrams draw exactly the imports in the actual `ROOTS`,
`ROOT`, and theory headers, and that the session chart has one square per
remaining registered session.

## Assurance boundary

### Established within the models

- the seven sessions represented in the result table and their registered theories build;
- the theory sources contain no `sorry` or `oops`;
- named results follow from the definitions, locales, and assumptions stated
  in the theories;
- RAC's pair inventory, witnesses, and 60 normal forms are checked in the
  Isabelle kernel rather than asserted from an external enumeration.

### Not established

- model-to-code refinement (Isabelle to Rust, Solidity, or EVM);
- distributed-runtime correctness: locks, timeouts, rollback, finality,
  concurrent interleaving, network liveness, or adversarial BFT execution;
- external facts and operations: authorization and identity policy, replay
  protection in deployed code, cryptographic implementation correctness, legal truth, live
  deployment, operational security, or audit status.

These are open or external obligations, not implied consequences of a green
proof build.

## Reproduce the proofs

For the independent protected-obstruction companion only, Isabelle2025-2 is
enough; it extends `HOL` and does not require AFP:

```bash
isabelle build -c -D Protected_Behavior_Obstructions Protected_Behavior_Obstructions
```

Read its [scope](Protected_Behavior_Obstructions/README.md) and
[cross-prover map](Protected_Behavior_Obstructions/CROSS_PROVER_MAPPING.md)
before comparing it with the canonical Lean development, published separately as
[observer-patch-holography](https://github.com/FloatingPragma/observer-patch-holography).

### Prerequisites

- Isabelle `2025-2`
- an AFP checkout compatible with that Isabelle release
- the AFP `ADS_Functor` session available through registration or `-d`

Register the AFP once:

```bash
isabelle components -u /path/to/afp/thys
```

Check the original proof chain and independent companion from the repository root:

```bash
isabelle build \
  -d . \
  -d /path/to/afp/thys \
  Cross_Domain_State_Preservation Regulatory_Action_Composition \
  Cross_Chain_Message_Integrity Preemptive_Lock_Correctness \
  Evidence_Atomic_Binding Evidence_Binding_Composition \
  Protected_Behavior_Obstructions
```

Expected completion includes:

```text
Finished Cross_Domain_State_Preservation
Finished Regulatory_Action_Composition
Finished Cross_Chain_Message_Integrity
Finished Preemptive_Lock_Correctness
Finished Evidence_Atomic_Binding
Finished Evidence_Binding_Composition
Finished Protected_Behavior_Obstructions
```

Generate a session document in a chosen output directory:

```bash
isabelle build \
  -d . \
  -d /path/to/afp/thys \
  -o document=pdf \
  -o document_output=/path/to/output \
  Regulatory_Action_Composition
```

Isabelle's build output may be named `document.pdf`. That is a transient build
artifact. A tracked public reading copy is accepted only under
`<Session>/release/<Session>.pdf`, with the exact case-sensitive session name.
Generic `document.pdf` files are not public release artifacts.

The [message-integrity build instructions](Cross_Chain_Message_Integrity/README.md#reproduction)
provide the dated AFP archive and digest used in Continuous Integration.

To check the composition session and its source inputs directly:

```bash
node Evidence_Binding_Composition/verify-source.mjs
isabelle build -b -j 1 -o threads=1 -o parallel_proofs=0 \
  -d /path/to/ADS_Functor -d . Evidence_Binding_Composition
```

Here `/path/to/ADS_Functor` is the extracted entry directory containing `ROOT`.
The composition session sets `document = false`; its separate technical
document uses `pdflatex` and `bibtex`:

```bash
node Evidence_Binding_Composition/build-document.mjs output/Evidence_Binding_Composition
```

For the OIP prototype sessions, exact source-manifest bytes, logical-session
exports and the bounded wire consumers, use
[OIP reproduction](Oracle_Interoperability_Protocol/REPRODUCING.md).

An independent assurance claim should identify the exact commit, Isabelle and
AFP revisions, command, and resulting session log.

## Repository map

Each established artifact has its own directory. The OIP prototype groups
its base and extension sessions beneath one namespace:

| Path | Purpose |
| --- | --- |
| `ROOTS` | Registers the artifact session directories and the OIP prototype namespace; auxiliary audit sessions are invoked separately |
| `<Session>/` | One directory per catalog artifact: the authoritative `*.thy` theories and the session `ROOT`. Sessions that produce a reading copy add `document/` (LaTeX source) and `release/` (session-named PDF and manifest); session-scoped docs such as a scope README or a cross-prover mapping live inside the same directory |
| `Oracle_Interoperability_Protocol/` | Base and extension prototype sessions declared with source subdirectories in ROOT, their exact compiler-input manifest, the typed transport, Full response and THRESHOLD model artifacts with their content locks, scope and reproduction instructions |
| `docs/assets/` | README banners for phone, medium and desktop widths, the grouped session overview and the foundation import views, with Mermaid sources (the session source holds the full graph) and narrow-screen variants |
| `FORMAL_MODEL_MAPPING.md` | Oraclizer theorem-to-target mapping, assumptions, gaps, and proposed tests |
| `CONTRIBUTING.md`, `SECURITY.md`, `CITATION.cff` | Review channels and proof reproduction, sensitive-report routing, and citation metadata |

Generated Isabelle heaps, transient `document.pdf` files, local output, editor
state, and machine-specific paths are excluded from the public tree.

## Independent review and contributions

The highest-value contributions are counterexamples, overly strong assumption
reports, model-scope challenges, reproduction results, and clarity fixes.
Theory changes are issue-first so that each session remains a coherent,
auditable artifact.

Read [CONTRIBUTING.md](CONTRIBUTING.md) before opening a Pull Request. Use the
issue forms for public proof or documentation questions. Report sensitive
vulnerabilities through [SECURITY.md](SECURITY.md), never in a public issue.
Support and project decision boundaries are in [SUPPORT.md](SUPPORT.md) and
[GOVERNANCE.md](GOVERNANCE.md).

## Publications and related work

- Jinwook Kim, *The Cross-Domain State Preservation Functor: A Mechanized
  Theory of Regulatory State Synchronization in Isabelle/HOL*,
  [arXiv:2604.03844](https://arxiv.org/abs/2604.03844).
- Jinwook Kim and Jonghun Hong, *A Regulatory Compliance Protocol for Asset
  Interoperability Between Traditional and Decentralized Finance in Tokenized
  Capital Markets*,
  [arXiv:2603.29278](https://arxiv.org/abs/2603.29278).
- Andreas Lochbihler and Ognjen Marić, *Authenticated Data Structures as
  Functors in Isabelle/HOL*,
  [AFP: ADS_Functor](https://www.isa-afp.org/entries/ADS_Functor.html).

Use [CITATION.cff](CITATION.cff), name the session used, and cite the exact
commit when referring to a mechanized artifact.

## License and disclaimer

The repository is licensed under the
[BSD 3-Clause License](LICENSE). The license includes warranty and liability
limitations. [DISCLAIMER.md](DISCLAIMER.md) summarizes the model, academic,
implementation, and deployment boundaries without replacing the license.

Maintainer: Jinwook Kim (Jay), `jay@oraclizer.io`.
