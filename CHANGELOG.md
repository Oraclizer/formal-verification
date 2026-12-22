# Changelog

All notable repository-level changes are documented here. Theory and mapping
history remains available in Git and in `FORMAL_MODEL_MAPPING.md`.

## Unreleased

- Checked ordered routing approvals, authenticated retained settlement after
  exit, and recovery of a replica reporting a competing receipt at the same
  sequence in the dynamic operational state preservation model.

- Added the scoped service extension for current certified orders,
  preserved receipts, checked restoration, and bounded progress in
  effective service slots.

- Added the dynamic operational state preservation model, with metered cutover, replay of issued publications and same-job replica installation after a membership change.

- Added the open regulatory scheduler and its exact ordinary-service proof, with the imported completion theorem and machine-checked controls.

- Added the shared operational trace contracts and the authorized selective rollback model, including its scoped restoration, terminal-effect and case-budget proofs.

- Redrew both architecture diagrams. The session map draws the sessions as
  stations on their import lines and the OIP extension sessions as one square
  per session, grouped by purpose; the four negotiation-model sessions that
  import Isabelle/HOL only are drawn as outlines. The theory map draws the
  direct imports as a layered graph on wide windows and as arcs on narrow
  ones. Each diagram has phone, medium and landscape versions chosen by README
  column width, like the banner, so no version is enlarged past its design
  size. The repository health check requires the three versions and compares
  every station, line and square they draw with `ROOTS`, `ROOT` and the theory
  headers. Formal sources, proofs and claims are unchanged.

- Updated the public text for the OIP v0.6.2 binding. The README, the OIP
  namespace guide and its reproduction steps describe the extension sessions
  and the THRESHOLD export, and the contribution, security, citation and
  mapping files point to the OIP namespace. Both architecture diagrams now
  show their narrow versions in windows up to 1121px wide, matching the README
  column bands of the banner, and the repository health check requires those
  sources. The OIP extension panel no longer leaves light notches at its seam,
  and the foundation view description no longer limits the session overview
  to seven artifacts. Formal sources, proofs and claims are unchanged.

- Summarized the 167 OIP extension sessions in six purpose groups in the
  session overview. The base graph and the full Mermaid dependency graph keep
  every edge.

- Extended the OIP namespace with 120 sessions for OIP v0.6.2. The additional
  comparison models cover configured threshold admission, retained outcomes
  and selected reference storage boundaries under their stated premises.
  Added the THRESHOLD raw-packet export and its content lock, and bound the
  typed transport, Full response and THRESHOLD artifacts to the signed
  [OIP v0.6.2 release](https://github.com/Oraclizer/oip-spec/releases/tag/v0.6.2)
  commit.

- Extended the OIP namespace with 47 sessions for OIP v0.6.1 that cover state
  commitment sync, scoped response codes and the reference `Write` path, and
  bound the typed transport and Full response exports, with their source,
  compiler and content identities, to the signed
  [OIP v0.6.1 release](https://github.com/Oraclizer/oip-spec/releases/tag/v0.6.1)
  commit.

- Split the README banner into phone, medium and desktop versions chosen by
  the width of the README column, so tablets and unfolded phones no longer
  show the tall phone banner. The banner lettering is drawn as outlines of
  Inter (SIL Open Font License 1.1), so every device shows the same type. The
  repository health check requires the three versions, their canvases and the
  outlined lettering. Formal sources, proofs and claims are unchanged.

- Added the OIP prototype namespace `Oracle_Interoperability_Protocol`, built
  on Evidence Atomic Binding. Its nine base sessions hold conditional HOL
  models of the product, reference profile, record reopening, recovery
  boundary and message interfaces, with manually maintained Rust source
  correspondence and an exact compiler-input manifest.

- Changed pull-request proof CI from unconditional whole-repository builds to
  source-derived affected-session closure checks. Every changed Isabelle
  session and local downstream consumer is selected, proof-control changes
  force the complete graph, documentation-only changes avoid native builds,
  and pushes to `main` still validate the full graph. Added selector/coverage
  tests, auxiliary composition-audit checking, source-aware Isabelle heap
  reuse without weakening Isabelle's own currency checks, and a manually
  requested cache-independent clean replay. A complete build now uses the four
  cores of the hosted runner and may take up to four hours.

- Synchronized the architecture views with direct theory imports and all
  seven registered artifact sessions. Corrected stale foundation edges and
  alternative text, distinguished auxiliary audit sessions, and added source-derived
  diagram regeneration and edge checks. Formal sources, claim ledgers and
  source manifests are unchanged.

- Added `Evidence_Binding_Composition` as a child of Evidence Atomic Binding.
  It characterizes finite funding allocations under supplied current contexts
  and connects actual source operations to fresh completed calls, historical
  projection and recovery of the existing call machine. Financial and
  regulatory applications retain their completed decisions. Current-cache,
  raw-order, original-reachability and fixed even-amount-policy controls delimit
  the result, including both forbidden unit moves under one guard removal.
  Added the session's source guide, model boundary and proof/document reproduction
  commands. Existing parent operations and external implementation obligations
  remain unchanged; implementation refinement remains unestablished.

- Added `Evidence_Atomic_Binding` as a child of reservation correctness. It
  connects controlled source outcomes and immutable terminal records to actual
  credit, return, regulatory, primary and recovery consumers. Joint allocation
  and credit/return exclusion accompany completed current/history/raw response
  relations, fresh-call revision order, root continuation and funding/decision
  results. Concrete controls distinguish weakened guards and unknown effects.
  Source, authority, durability and runtime correspondence boundaries remain
  explicit. Added source verification, technical-guide reproduction, product
  mapping and the named proof build.

- Added `Preemptive_Lock_Correctness`, extending the existing message session
  with complete-footprint reservations, replaceable worker leases, source
  non-reuse, evidence-based release, exclusive financial settlement, rooted
  funding and complete-journal recovery. The 25-theory session includes
  actual-consumer controls and semantic mutations. Runtime refinement and
  independent terminal consensus remain unestablished. Registered the named
  CI build, source integrity checks and explicit implementation obligations.

- Added `Cross_Chain_Message_Integrity`, extending RAC with authenticated
  source facts, destination-credit uniqueness, constructive route equivalence,
  an exact local-marker criterion, a checked contextual summary and concrete
  regulatory consumers. The ten-theory session includes kernel-checked examples and
  semantic boundary witnesses. Source/crypto/current-context assumptions and
  unverified runtime correspondence remain explicit. Added source integrity
  checks, reproducible document sources, mapping and named-session CI.

- Added the independent `Protected_Behavior_Obstructions` named session, its
  `PARTIAL / NO SAME` scope, folder-local cross-prover mapping, bounded
  controls, and a pinned Isabelle2025-2 Continuous Integration build. The
  companion has no Oraclizer implementation or product-refinement target.
- Replaced the README Mermaid block with a tracked SVG of the theory
  architecture. GitHub renders a Mermaid block inside an iframe whose `src`
  carries a URL fragment, so browsers scrolled that iframe into view on load and
  opened the landing page in the middle of the README instead of at the top. The
  Mermaid definition is kept next to the SVG as the diagram source, and the SVG
  is now a required public-surface file.
- Improved the RAC reading copy by making its exact parent-session identifier
  safely breakable and replacing narrow description-list blocks with
  full-width result-group paragraphs.
- Defined the repository as a production-maintained public research surface
  while keeping implementation, deployment, audit, legal, and refinement
  readiness explicitly outside that designation.
- Gave the RAC title/abstract, table of contents, and body separate page
  boundaries in the tracked session document.
- Added `Regulatory_Action_Composition` as a standalone child session of
  `Cross_Domain_State_Preservation`, importing only the concrete regulatory
  instance.
- Added the complete outcome, pair-classification, legal-effect,
  transfer-gate, trace/frame, atomic-queue, and finite-normal-form theory.
- Standardized tracked reading copies as
  `<Session>/release/<Session>.pdf`; generic `document.pdf` files are build
  outputs and are no longer tracked as releases.
- Extended the public mapping, repository health checks, contribution
  guidance, citation metadata, and landing page for the two-session layout.
- Replaced AFP-resubmission-candidate wording with the actual artifact and
  publication status.
- Reworked the public landing page around proof scope, theory architecture,
  reproduction, explicit nonclaims, and reader navigation.
- Added security, conduct, support, governance, disclaimer, citation,
  contribution, issue, Pull Request, dependency, and repository-health
  surfaces.
- Added an accessible repository banner and machine-checked public-surface
  validation.
- The ten CDSP theories remain unchanged; RAC is a separate dependent session.
