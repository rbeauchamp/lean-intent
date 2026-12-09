# The refinement link

**A refinement link** (`LeanIntent.Refines`, `LeanIntent.fulfils`, `LeanIntent.Refines.meets`): a proof that the code meets its specification, and a proof that the specification refines the intent record, compose into a proof that the code fulfils the intent (`fulfils`) and, once the domain hypotheses are discharged on the implementation, meets the intent record (`Refines.meets`).

Module: `LeanIntent/Refinement.lean`.

**Complete in this version:** the refinement link with its transfer theorems.

A proof that an implementation meets the record binds the code a project runs only where the project says which constant that code is: [the implementation of a deliverable](implementation.md) holds the constant and the proof that it meets the deliverable's record together, either directly (`LeanIntent.Implementation d`, `d.record.Meets subject`) or through a refinement projection (`LeanIntent.ImplementationVia d view`, `d.record.Meets (view subject)`, constructed directly from `Refines` via `ImplementationVia.ofRefines`) so an executing constant of type `A` can be bound directly without defining a proof-side `W` wrapper constant as the recorded subject.

## Worked examples

- [`LeanIntentExamples/Transfer.lean`](../LeanIntentExamples/Transfer.lean): a refinement link carries the record's guarantees to the mapping's image, not to the implementations themselves.
- [`LeanIntentExamples/Sorting.lean`](../LeanIntentExamples/Sorting.lean), described with [the obligations](obligations.md#worked-examples): the corrected sorting record is fulfilled by `List.mergeSort` through the refinement link.

## What is trusted

The refinement link adds nothing to [what the specification lists](../SPEC.md#what-is-trusted).
