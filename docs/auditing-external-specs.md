# Auditing external Lean specifications

Formal proofs verify that code meets its Lean statement, never that the statement says what the repository's prose claims or rules out trivial implementations. This guide explains how to apply `lean-intent`'s specification-adequacy and blind-reading discipline when auditing an external Lean 4 repository read-only—without modifying upstream files, adding `lean-intent` to the upstream `lakefile`, or matching `lean-intent`'s pinned Lean toolchain.

An external audit follows four stages:

| Stage | Goal | Runs via |
|---|---|---|
| 1. Read-only toolchain setup | Inspect the built upstream environment from a scratch file outside the repo | `lake env lean <scratch-file.lean>` |
| 2. Claim-to-theorem mapping | Compare every prose claim against the exact elaborated Lean type and definitions | `#check @...`, `pp.*` options, `#print` |
| 3. Standalone adequacy and closure checks | Test vacuity, refutability, progress, degenerate implementations, axioms, and constant closure | Kernel-checked `example` proofs, `#print axioms`, `run_cmd` |
| 4. Fresh-session blind formalization | Formalize prose claims independently without seeing upstream theorems and compare formally | Isolated session + bidirectional Lean theorems |

## 1. Read-only setup in the target repository's toolchain

Keep the upstream repository strictly untouched so your audit cannot drift from upstream history or pollute its build configuration:

1. Build the upstream repository with its own pinned `lean-toolchain` (or reuse its already-built `.lake/build` artifacts) and verify `git status` is clean.
2. Put every audit file in a disposable directory **outside** the repository (for example, `../audit/Audit.lean` or a temporary scratch directory), never inside the target repo's source tree or `lakefile`.
3. Run your standalone audit file from the upstream repository root with `lake env lean ../audit/Audit.lean`. Lake automatically selects the upstream repository's `lean-toolchain` and sets `LEAN_PATH` to its compiled `.olean` files, so the audit works even when the upstream repository pins a different Lean 4 release than `lean-intent` ([toolchain compatibility](../SPEC.md#toolchain-compatibility-and-upgrading)).
4. Omit a leading `module` header in standalone audit files. Under Lean's module system, a `module` file sees imported theorems and non-exposed definitions as axioms unless imported with `import all`; a plain non-`module` file imports upstream modules in full so you can unfold definitions and inspect proofs directly (see [module files](../SPEC.md#module-files) and [cone exclusion](cone-exclusion.md)).

## 2. Claim-to-theorem mapping against elaborated declaration types

Begin from the claims the upstream repository actually makes in its README, specification documents, papers, comments, and docstrings. Build a table pairing each prose claim with the exact Lean declaration cited to establish it (or mark the claim **unproved** if no declaration corresponds to it).

Never judge what a theorem proves from its identifier, docstring, or informal summary. Elaborate the declaration in your external audit file with full pretty-printing and inspect every predicate and helper definition it references:

```lean
import TargetPkg.Spec

set_option pp.all true in
#check @TargetPkg.mainTheorem

set_option pp.explicit true in
set_option pp.coercions.types true in
set_option pp.instances true in
set_option pp.notation false in
#check @TargetPkg.mainTheorem

#print TargetPkg.KeyPredicate
```

Read every elaborated declaration type—binders, implicit arguments, instances, and unfolded predicates included—against five recurring elaboration traps:

| Elaboration trap | What hides in surface syntax | What to check in the elaborated type |
|---|---|---|
| Quantifiers and scope | `section` `variable` declarations, implicit `{...}` binders, existential vs. universal quantifiers, or theorems fixed to a single concrete parameter | Confirm every universally claimed input is actually universally quantified at the top level rather than fixed, shadowed, or constrained to a narrow subtype |
| Hidden hypotheses | Preconditions tucked into typeclass assumptions (`Nonempty`, `Inhabited`, `Lawful...`), bundled structure invariants, or domain predicates callers never discharge | Check whether real callers can satisfy every hypothesis and whether any hypothesis restricts the theorem to a tiny or empty subset of inputs |
| Coercions | Silent `↑` coercions (`Nat → Int`, `Int → Rat`, `Fin n → Nat`, `BitVec` truncation/widening, subtype `.val` projections) | Enable `pp.coercions.types` and `pp.explicit` to confirm arithmetic and equality hold over the claimed domain rather than a widened or wrapped image |
| Typeclass instances | Local, custom, or unlawful instances (`BEq` without `LawfulBEq`, custom `Ord`/`LT`/`Decidable`, arbitrary `Inhabited` defaults) | Enable `pp.instances` and `#print` resolved instances; a property over `[BEq α]` without `[LawfulBEq α]` says nothing about `=` |
| Totalized operations | Total Lean defaults for partial operations (`Nat` truncated subtraction `a - b = 0` when `a < b`, division by `0` returning `0` and modulo by `0` returning the dividend `a % 0 = a`, `getD`/`get!` fallback values, integer division sign rules, floating-point `NaN`) | Enable `pp.notation false` to see exact operations (`Nat.sub`, `Int.tdiv`, `List.getD`) and verify boundary inputs cannot satisfy the postcondition by accident |

Check **proof-to-execution linkage** alongside every claim: confirm whether the theorem constrains the exact definition executed by the library or CLI entry point, or an independent simplified model whose correspondence to the executable code is only asserted in prose (see [implementation](implementation.md) and [execution](execution.md)).

Record each mapped claim with an honest evidence label:

- **Proved:** cite the exact declaration name and its elaborated scope, including every hypothesis and instance it requires.
- **Argued:** justified by reading or derivation without a kernel-checked theorem (cite the exact files and lines).
- **Observed / measured:** seen on concrete runs or inputs, never presented as a universal guarantee.
- **Assumed:** an unproved hypothesis or external boundary (FFI, compiler, hardware, external tool).
- **Open / unproved:** claimed in prose with no supporting theorem, or blocked by an unresolved gap.

## 3. Standalone adequacy, degeneracy, and constant-closure checks

Even without importing `lean-intent`, you can apply its core adequacy checks ([obligations](obligations.md), [degenerate subjects](degenerate-subjects.md), [pairs](pairs.md), and [cone exclusion](cone-exclusion.md)) as standalone kernel-checked `example` theorems and a short `run_cmd` closure audit run via `lake env lean`.

| `lean-intent` concept | Standalone out-of-tree check | What a failure or witness proves |
|---|---|---|
| `O2` / `O2Run` (satisfiability & inhabitance) | Prove `∃ x, Hyps x` (on realistic non-trivial inputs) and `∃ w, Spec w`; probe `∀ x, Hyps x → False` when hypotheses look suspect | A theorem whose hypotheses are unsatisfiable holds vacuously; a specification with no model cannot be fulfilled |
| `O3` (refutability) | For each property clause `P_i`, prove `∃ w, ¬ P_i w` | A clause no subject can violate is a tautology or inverted guard that enforces nothing |
| `O4` (progress / non-idleness) | Test whether a no-op step (`fun s => s`), a constant component in a function bundle, or an always-refusing subject (`fun _ => none`, `fun _ => .error ...`, `fun _ => false`) satisfies `Spec` | Proving `Spec noop` demonstrates that the specification permits doing nothing or always refusing |
| `Verdicts` (degenerate implementations) | Test the type-driven closed family from [degenerate subjects](degenerate-subjects.md) and [interim checks](../skills/intent-first/references/interim-checks.md): empty/default constants (`[]`, `#[]`, `""`, `none`, `0`, `false`, `true`, `default`, nullary constructors, or `∀ c, ¬ Spec (fun _ => c)`), identity (`fun x => x`), and argument/field projections | Proving `Spec degen` gives a kernel-checked counterexample showing the specification admits a trivial shortcut |
| `Cone` + `AXIOMS` (independence & trust boundary) | Run `#print axioms` and a kernel constant-closure walk over statement closure (`includeProofs := false`) and full proof/runtime closure (`includeProofs := true`) | Surfaces `sorryAx`, custom axioms, `native_decide` / `decide +native` compiler-trust axioms (`._native.native_decide.ax_*` / `._native.decide.ax_*` on newer Lean 4 releases such as `v4.36.0`, or `Lean.ofReduceBool` / `Lean.trustCompiler` on older Lean 4 releases), spec-to-implementation circularity, `opaque`/`unsafe`/`partial`, `@[extern]`, and `@[implemented_by]` |

### Checking vacuity, refutability, progress, and degenerate subjects

Write standalone `example` declarations in your scratch file importing the upstream specification module. Where a specification is adequate, you should be able to witness non-trivial satisfiability (`O2`), refute each clause (`O3`), and prove that no-op and degenerate subjects fail (`O4` / `Verdicts`). Conversely, if Lean accepts a proof that a degenerate subject **meets** the specification, you have a machine-checked counterexample to the specification itself:

```lean
def SortSpec (f : List Int → List Int) : Prop :=
  ∀ l, (f l).Pairwise (· ≤ ·)

def StepSpec (step : Nat → Nat) : Prop :=
  ∀ n, n ≤ step n

example : ∃ l : List Int, 2 ≤ l.length ∧ ¬ l.Pairwise (· ≤ ·) :=
  ⟨[2, 1], by decide⟩

example : ∃ f, ¬ SortSpec f :=
  ⟨fun _ => [2, 1], fun h => by
    have h1 := h []
    simp at h1⟩

example : SortSpec (fun _ => []) :=
  fun _ => List.Pairwise.nil

example : StepSpec (fun s => s) :=
  fun n => Nat.le_refl n
```

In this synthetic example, the input domain has non-trivial unsorted lists (`O2` inhabitance) and `SortSpec` is refutable (`O3`), yet the constant empty-list function satisfies it (`Verdicts` counterexample) because permutation preservation was omitted; similarly, `StepSpec` admits the identity step (`O4` counterexample) because it requires only non-decrease rather than progress. For richer subject types—such as functions over structures, inductive types, or stateful actions—enumerate constant functions, the identity, and every argument/field projection systematically following [the type-driven degenerate families](../skills/intent-first/references/interim-checks.md) (and check precondition-postcondition pairs `∃ x, Pre x` per [pairs](pairs.md) so guarded clauses cannot pass on an empty input domain).

### Auditing axioms and kernel constant closure

Run `#print axioms` on every headline theorem first:

```lean
#print axioms TargetPkg.mainTheorem
```

A standard Lean proof depends only on a subset of Lean's three axioms (`propext`, `Classical.choice`, `Quot.sound`). Flag any occurrence of `sorryAx`, custom declared `axiom`s, or compiler-trust axioms introduced by `native_decide` and `decide +native`: per-declaration `._native.native_decide.ax_*` / `._native.decide.ax_*` axioms on newer Lean 4 releases (including `v4.36.0`), or `Lean.ofReduceBool` / `Lean.trustCompiler` on older Lean 4 releases.

Because `#print axioms` and `Lean.collectAxioms` alone do not show whether a specification secretly references its own implementation, hides logic behind `opaque`, hides axioms or runtime dependencies inside recursive `partial def` `._unsafe_rec` bodies (which `#print axioms` and `Lean.collectAxioms` do not descend into), or swaps out compiled code via `@[implemented_by]` or `@[extern]`, pair them with a compact `run_cmd` constant-closure audit in the same scratch file:

```lean
import Lean
open Lean Elab Command

def auditClosure (root : Name) (includeProofs : Bool := true)
    (forbidden : List Name := []) : CommandElabM Unit := do
  let env ← getEnv
  if (env.find? root).isNone then
    throwError "unknown declaration: {root}"
  let stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let collected ← Lean.collectAxioms root
  let mut visited : NameSet := {}
  let mut queue : List Name := [root]
  let mut nonStdAxioms : Array Name := #[]
  let mut opaqueDecls : Array Name := #[]
  let mut unsafeDecls : Array Name := #[]
  let mut partialDecls : Array Name := #[]
  let mut externDecls : Array Name := #[]
  let mut implByDecls : Array (Name × Name) := #[]
  let mut forbiddenHits : Array Name := #[]
  let mut missingDecls : Array Name := #[]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if visited.contains n then continue
      visited := visited.insert n
      let userName := Lean.privateToUserName n
      if forbidden.any fun bad => bad.isPrefixOf n || bad.isPrefixOf userName then
        forbiddenHits := forbiddenHits.push n
      if Lean.isExtern env n then
        externDecls := externDecls.push n
      if let some target := Lean.Compiler.getImplementedBy? env n then
        implByDecls := implByDecls.push (n, target)
      match env.find? n with
      | none => missingDecls := missingDecls.push n
      | some ci =>
        if ci.isAxiom && !stdAxioms.contains n then nonStdAxioms := nonStdAxioms.push n
        if ci.isUnsafe then unsafeDecls := unsafeDecls.push n
        if ci.isPartial && !partialDecls.contains n then partialDecls := partialDecls.push n
        let pushExpr (q : List Name) (e : Expr) : List Name :=
          e.getUsedConstants.foldl (init := q) fun acc c =>
            if visited.contains c then acc else c :: acc
        queue := pushExpr queue ci.type
        match ci with
        | .defnInfo val =>
          queue := pushExpr queue val.value
        | .thmInfo val =>
          if includeProofs then queue := pushExpr queue val.value
        | .opaqueInfo val =>
          opaqueDecls := opaqueDecls.push n
          let unsafeRec := Lean.Compiler.mkUnsafeRecName n
          if let some uci := env.find? unsafeRec then
            if includeProofs then
              if !visited.contains unsafeRec then queue := unsafeRec :: queue
            else if uci.isPartial && !partialDecls.contains unsafeRec then
              partialDecls := partialDecls.push unsafeRec
          if includeProofs then queue := pushExpr queue val.value
        | .inductInfo val =>
          for c in val.all ++ val.ctors do
            if !visited.contains c then queue := c :: queue
        | .ctorInfo val =>
          if !visited.contains val.induct then queue := val.induct :: queue
        | .recInfo val =>
          for c in val.all do
            if !visited.contains c then queue := c :: queue
          for r in val.rules do
            queue := pushExpr queue r.rhs
        | _ => pure ()
  IO.println s!"root={root} includeProofs={includeProofs} visited={visited.size}"
  IO.println s!"collectAxioms={collected.toList}"
  IO.println s!"nonStdAxioms={nonStdAxioms.toList} opaque={opaqueDecls.toList} unsafe={unsafeDecls.toList} partial={partialDecls.toList}"
  IO.println s!"extern={externDecls.toList} implBy={implByDecls.toList} forbidden={forbiddenHits.toList} missing={missingDecls.toList}"
```

Run `auditClosure` in two complementary modes:

1. **Statement/meaning closure (`includeProofs := false`, passing implementation names in `forbidden`):** inspects the definitions that enter a specification or theorem statement without descending into theorem proofs, opaque bodies, or recursive `partial def` `._unsafe_rec` bodies—analogous to [cone exclusion](cone-exclusion.md)—to detect specs that circularly reference the implementation (or Lean-generated auxiliary helpers under it), unexpected `opaque` or `partial` constants, or custom axioms.
2. **Full proof and runtime closure (`includeProofs := true`):** inspects both the theorem and the executing implementation constant to surface `sorryAx`, custom axioms, compiler-trust axioms, `opaque`, `unsafe`, `partial`, `@[extern]`, and `@[implemented_by]` bindings. Because Lean 4 elaborates a recursive `partial def` as an `.opaqueInfo` stub paired with an auxiliary `.defnInfo` named by `Lean.Compiler.mkUnsafeRecName` (`._unsafe_rec`), neither `#print axioms` nor `Lean.collectAxioms` descends into `partial def` `._unsafe_rec` bodies; `auditClosure` with `includeProofs := true` follows `._unsafe_rec` explicitly so `nonStdAxioms`, `partial`, `extern`, `implBy`, `unsafe`, and `forbidden` still catch what lives inside recursive `partial def`s even when `collectAxioms` is empty. Whenever `implBy` reports `(n, target)`, audit `target` separately as well, because compiled code runs `target` instead of the logical definition `n` (and check for `@[csimp]` compiler rewrites in the upstream codebase whenever runtime equivalence matters).

Note that internal `Lean.*` metaprogramming helper names can vary slightly across older Lean 4 releases; if an older upstream toolchain rejects a helper such as `Lean.Compiler.getImplementedBy?`, `Lean.isExtern`, or `Lean.Compiler.mkUnsafeRecName` (which can be written as `n.mkStr "_unsafe_rec"` on older Lean 4 releases), adapt that call to the upstream toolchain's `Lean` headers rather than changing the upstream `lean-toolchain`.

## 4. Fresh-session blind formalization of prose claims

Reading an upstream theorem before formalizing its prose creates anchoring bias: once you see a subtle extra hypothesis or missing clause, it is easy to rationalize it as intended. Before concluding that a theorem matches its documentation—or before filing a spec-drift issue—run a fresh-session blind formalization of the prose claim itself.

Apply the three-path isolation discipline from [blind formalization](../skills/intent-first/references/blind-formalization.md):

1. **Assemble a minimal blind directory outside the repository:** include only `claims.md` (the exact prose claims quoted verbatim from the upstream README, paper, or specification, with no theorem names or audit commentary) and `types.lean` or `input-format.md` (only the public input/output type definitions or data format, stripped of theorems, proofs, and implementations).
2. **Keep the protected set out of reach:** here the protected set is the upstream theorem statements, proofs, implementation code, and your own audit notes. Start a fresh isolated session with no shared conversation or memory—closing local machine file access (prefer a tool-free stateless API request, or an OS read restriction verified with a canary file), disabling network and connected-app tools and stored state, and recording the trusted assumption that the provider runs no unreported tools or retrieval.
3. **Label public-repository caveats honestly:** external open-source repositories are often already public and may predate the model's training cutoff. Do not pretend a reading of a pre-cutoff public repository is fully blind: record the repository's publication date and the model's documented training cutoff, still close local files and network tools so the session cannot fetch current files, and label the result honestly as a weaker reading whose independence is reduced by prior public availability (see [when part of the protected set is already reachable](../skills/intent-first/references/blind-formalization.md#when-part-of-the-protected-set-is-already-reachable)).
4. **Formalize at full strength:** ask the blind reader to state what the prose promises as a Lean proposition `BlindSpec` over `types.lean` (or as concrete inputs and expected verdicts when the domain or type itself is in question), plus a plain-English list of every ambiguity the prose left open.
5. **Compare formally in `lake env lean`:** place the blind formalization alongside the upstream specification in your external scratch file and check both implication directions—proving each direction that holds and constructing a concrete kernel-checked witness for every direction that fails:

```lean
def UpstreamSortSpec (f : List Int → List Int) : Prop :=
  ∀ l, (f l).Pairwise (· ≤ ·)

def BlindSortSpec (f : List Int → List Int) : Prop :=
  ∀ l, (f l).Pairwise (· ≤ ·) ∧ (f l).Perm l

example : ∀ f, BlindSortSpec f → UpstreamSortSpec f :=
  fun _ h l => (h l).1

example : ∃ f, UpstreamSortSpec f ∧ ¬ BlindSortSpec f :=
  ⟨fun _ => [], fun _ => List.Pairwise.nil, fun h => by
    have hPerm := (h [1]).2
    simp at hPerm⟩
```

### Triaging findings before reporting upstream

Use the comparison and closure outputs to separate actionable findings from noise before contacting upstream maintainers:

- **Soundness, vacuity, or hidden-trust findings:** unsatisfiable hypotheses, non-standard axioms, `sorryAx` (including inside recursive `partial def` `._unsafe_rec` bodies missed by `#print axioms`), unmentioned `native_decide` / `decide +native` compiler-trust axioms (`._native.native_decide.ax_*` / `._native.decide.ax_*` on newer Lean 4 releases, or `Lean.ofReduceBool` / `Lean.trustCompiler` on older releases), or unsound `@[implemented_by]`/`@[extern]` mismatches. Check the upstream repository's `SECURITY.md` first and report soundness or audit-bypass bugs privately whenever a private vulnerability reporting policy exists.
- **Prose-vs.-theorem specification drift:** the upstream theorem is sound as stated, but weaker than the prose claims (backed by your elaborated `#check` output and a minimal kernel-checked witness satisfying `UpstreamSpec` while violating `BlindSpec`). Report both sides neutrally: either strengthen the theorem or narrow the prose to match what is actually proved.
- **Proof-to-execution gap:** the theorem proves a property of a simplified model rather than the executing function, or leaves runtime wrappers unlinked. State the exact boundary clearly.
- **Benign ambiguity or intentional narrowing:** differences where the prose was merely imprecise and the theorem reflects a sensible engineering boundary. Distinguish these clearly from defects so maintainers can prioritize cleanly.

## 5. Moving from an out-of-tree audit to full `lean-intent` adoption

An out-of-tree audit is a point-in-time external review: it checks only the declarations and counterexamples the auditor writes manually, leaves no CI regression gate in the repository, and cannot enforce owner confirmation, committed built-module theorem coverage, anti-forged type-code checks, or compiled binary reachability.

| Capability | Out-of-tree audit (this guide) | Isolated `lean-intent` package (`init --isolated`) | Direct `lean-intent` dependency |
|---|---|---|---|
| Modifies upstream `lakefile` or library dependencies | No | No (lives in `specification/` sub-package) | Yes (`[[require]]` in root `lakefile.toml`) |
| Works when target pins a different Lean toolchain | Yes | Requires `lean-intent`'s pinned toolchain | Requires `lean-intent`'s pinned toolchain |
| Machine-checked `O1`–`O5`, `Verdicts`, `OPair`, `Cone` | Manual standalone `example` / `run_cmd` | Automatic goal formers + CI gate | Automatic goal formers + CI gate |
| Owner confirmation (`OwnersLog` / `Confirmation`) | No | Optional (`--with-owners-log` / `--require-confirmation`) | Optional (`--with-owners-log` / `--require-confirmation`) |
| Built-module theorem coverage (`Required`) & `CodeAudit` | No | Yes | Yes |
| Compiled IR reachability from `main` (`Execution`) | No | Yes (`--parent <path>` for parent executables) | Yes |

Move from an out-of-tree audit to full `lean-intent` adoption when you own or maintain the repository (or are collaborating with its maintainers), can align on `lean-intent`'s pinned Lean toolchain ([toolchain compatibility and upgrading](../SPEC.md#toolchain-compatibility-and-upgrading)), and want specification adequacy enforced on every pull request rather than re-audited by hand:

- **Keep the core package dependency-free with `lean-intent init --isolated`:** run `lean-intent init --isolated` (via `scripts/lean-intent.sh` from a `lean-intent` checkout, or `lean-intent` on `PATH`) to scaffold a self-contained `specification/` Lake package that links your parent package automatically without adding `lean-intent` to the parent `lakefile`.
- **Render, confirm, and enforce post-build gates in CI with `lean-intent check`:** build `specification/`, render plain-English restatements (`render`), record owner confirmation in Git/ADRs (or opt into in-Lean `OwnersLog` provenance via `lean-intent init --isolated --with-owners-log` and `lean-intent answer`), add `Required` and implementation declarations, and run `lake exe lean-intent check --parent ..` in CI (adding `--exclude-module` / `--exclude-decl` to enforce `Cone`, `--strict` when every non-exempt executable must run a deliverable, `--no-awaiting` to reject unimplemented placeholders, and `--require-confirmation` when enforcing an `OwnersLog`) to verify `Cone`, `CodeAudit` (when `LeanIntent.Ty.Stands` is imported), opt-in `Confirmation`, `Implementation`, `Required`, worker-isolated `Execution`, and standard-axiom auditing in one command:

```sh
lean-intent init --isolated
(cd specification && lake build --wfail && lake exe lean-intent render Specification.Starter.starterExplained && lake exe lean-intent check --parent ..)
# When opting into in-Lean OwnersLog provenance (init --isolated --with-owners-log + answer):
(cd specification && lake build --wfail && lake exe lean-intent check --require-confirmation --parent ..)
```

See the [full `lean-intent` specification](../SPEC.md), the [Turnkey CLI Reference](../SPEC.md#turnkey-cli-reference), and the [`intent-first` skill](../skills/intent-first/SKILL.md) for the complete end-to-end workflow from intent capture through confirmed specifications and proved implementations.

## What stays trusted

Besides Lean's kernel, its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the upstream repository's pinned toolchain, an out-of-tree audit leaves four things outside machine proof:

- **Audit completeness:** a standalone scratch file checks only the claims, witnesses, degenerate families, and declarations the auditor explicitly writes into it, and provides no automated guard against later upstream commits.
- **Closure-script scope:** `auditClosure` above is an unproved inspection helper (unlike `LeanIntent.Cone.checkRecord`, which proves `checkRecord_eq_ok_iff` and tracks inductive recursors directly); it trusts the upstream toolchain's `Environment.find?`, `Expr.getUsedConstants`, `collectAxioms`, `isExtern`, `getImplementedBy?`, and `mkUnsafeRecName` implementations, relies on its explicit `._unsafe_rec` traversal rather than `#print axioms` or `Lean.collectAxioms` (which do not descend into recursive `partial def` `._unsafe_rec` bodies), and does not verify compiled binary reachability from `main` (`LeanIntent.Execution`).
- **Blind-reading independence on public repositories:** when the audited repository is already public, prior inclusion in model training data can weaken independence even with local files and network tools closed, and provider-side unreported tools or state remain a trusted assumption ([blind formalization](../skills/intent-first/references/blind-formalization.md)).
- **External and runtime boundaries:** `@[extern]`, `@[implemented_by]`, `@[csimp]`, foreign libraries, build scripts, and CLI glue lie outside Lean's logical kernel; constant-closure inspection identifies those boundaries so you can inspect or report them rather than proving their runtime behavior.
