# Lean Intent

[![CI](https://github.com/rbeauchamp/lean-intent/actions/workflows/check.yml/badge.svg)](https://github.com/rbeauchamp/lean-intent/actions/workflows/check.yml) [![Latest Release](https://img.shields.io/github/v/release/rbeauchamp/lean-intent)](https://github.com/rbeauchamp/lean-intent/releases/latest) [![Lean v4.37.1](https://img.shields.io/badge/Lean-v4.37.1-blue)](lean-toolchain) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE) [![Antigravity Plugin](https://img.shields.io/badge/Antigravity-plugin-0f172a)](plugin.json)

Formal verification proves that code meets its specification, never that the specification says what its owner meant. Lean Intent helps Lean projects—and the coding assistants working in them—settle what is actually wanted before any code is written, with zero external dependencies and zero tests.

## Overview

Before anyone writes implementation code, Lean Intent turns your plain-language intent into a checked specification and keeps you in control of every contract decision (see the [full specification and workflow diagram](SPEC.md) for details):

- **Catches weak or vacuous specifications early:** Proves your specification is non-trivial and rejects degenerate shortcuts before coding begins.
- **Exposes hidden ambiguities with a blind second reading:** Independently formalizes your words in a fresh session and compares both specifications formally so disagreements surface up front.
- **Keeps attribution honest in plain English:** Renders a readable restatement grounded in your mission and prior direction—without blocking implementation on sign-off ceremonies, escalating only genuine ambiguity, irreversible actions, or weakened guarantees or kept owner requirements—and proves your implementation fulfills the record.

## Quick Install

Install the Antigravity plugin (bundles the `capture-intent` and `intent-first` skills):

```sh
agy plugin install https://github.com/rbeauchamp/lean-intent
```

Add the zero-dependency Lean 4 (`v4.37.1`) library to your project's `lakefile.toml`, replacing `<latest-release-tag>` with a signed release tag from [GitHub Releases](https://github.com/rbeauchamp/lean-intent/releases/latest):

```toml
[[require]]
name = "lean-intent"
git = "https://github.com/rbeauchamp/lean-intent"
rev = "<latest-release-tag>"
```

### Updating

Antigravity does not auto-update URL-installed plugins; reinstall the plugin and advance your Lake pin (see [upgrade notes](SPEC.md#toolchain-compatibility-and-upgrading) for Lean `v4.36.0` / `v4.35.0` or upgrading from `import LeanIntent`):

```sh
agy plugin uninstall lean-intent && agy plugin install https://github.com/rbeauchamp/lean-intent
lake update lean-intent
```

## Usage

- **With Antigravity:** Invoke `/intent-first` (after `/capture-intent`) to carry a deliverable from plain-language intent through adequacy proofs, blind comparison, plain-English restatement checking, and proved implementation.
- **With the turnkey CLI:** Bootstrap an isolated starter specification package, build it, render its plain-language restatement, and run the core post-build gates out of the box (or run `./scripts/lean-intent.sh` from a checkout before adding `lean-intent` to `lakefile.toml`):

```sh
lake exe lean-intent init --isolated
(cd specification && lake build --wfail && lake exe lean-intent render Specification.Starter.starterExplained && lake exe lean-intent check)
```

For repositories opting into in-Lean `OwnersLog` confirmation provenance on top of Git/ADR review, initialize with `--with-owners-log`, record the owner's confirmation with `lake exe lean-intent answer`, rebuild, and enforce confirmation in CI with `lake exe lean-intent check --require-confirmation` (see [`LeanIntentExamples/Sorting.lean`](LeanIntentExamples/Sorting.lean) for a full proved deliverable and [SPEC.md](SPEC.md#turnkey-cli-reference) for every flag).

## Learn More & License

- Full specification, workflow diagram, CLI reference, module rules, checks, and Trusted Computing Base: [SPEC.md](SPEC.md)
- Feature specifications & worked examples: [docs/intent-record.md](docs/intent-record.md) · [docs/](docs/) · [LeanIntentExamples/](LeanIntentExamples/)
- Architecture Decision Records & agent skills: [docs/adr/README.md](docs/adr/README.md) · [skills/](skills/)
- Contributing, security & conduct: [CONTRIBUTING.md](CONTRIBUTING.md) · [SECURITY.md](SECURITY.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
- Licensed under the [MIT License](LICENSE).
