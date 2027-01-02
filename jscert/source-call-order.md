# Locate the first rejected request

The [policy check](source-call-visit.md) examines the requests made by
a nested expression. The [journal](JSourceCallOrderJournal.lean) records
the requests and their input worlds in VM step order. Two calls with
identical inputs may perform the same loop test. Both occurrences remain
in the journal.

[The machine proof](JSourceCallOrderMachine.lean) connects the computed
list with the VM. [The first refusal](JSourceCallOrderFirst.lean) splits
the log at a rejected request and proves that the rule accepted the
whole prefix. [The diagnostic](JSourceCallOrderDiagnose.lean) recovers
the states on both sides of the step, the argument path to the owning
function and the argument values. Under the JSCert entry conditions it
also gives the ordinary expression evaluation and the activation
record for that call.

[One expression](JSourceCallOrderExamples.lean) has two identical
arguments. Its seven requests include the same reset twice. A policy
rejecting the update after the first test fails at request index 2,
inside argument `[0]`. A different policy that rejects invocation 3
first fails at request index 3, inside argument `[1]`. Both indices
and the argument paths start at zero.

This result uses the [immediate call grammar](source-call-reader.md).
A refusal is relative to the supplied policy. It need not be a
JavaScript exception.
