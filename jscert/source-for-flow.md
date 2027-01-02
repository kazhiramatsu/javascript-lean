# Connecting a parsed JavaScript loop to the typed relation

```js
export function spin() { for (;;) { continue; } }
```

[ParsedFor.sound](JSourceForFlowPrograms.lean) applies to every source
that [ParsedFor.accept](JSourceForFlowSyntax.lean) recognizes through
the project's Flow module parser. [ParsedFor.examples](JSourceForFlowPrograms.lean)
includes all four combinations of an omitted or literal true guard
and an empty block or one containing an unlabelled continue.

## Boundaries of the translation

The accepted AST has one exported function named `spin`, no parameters
and one loop. The parser normalizes an omitted test to true and an
omitted update to the undefined value. [ParsedFor.lower](JSourceForFlowBody.lean)
reconstructs the loop with an explicit true test and no update in the
typed syntax. It rejects all other module shapes. This fragment is
defined by the normalized AST. It does not distinguish source spellings
which the parser maps to the same tree.

Flow executes the call from the initial module world. On the JSCert side
the correspondence starts at the loop statement, with an arbitrary
valid state and context. The body has no free variables. The initial
example uses the strict global context. The result makes no claim about
translating module linking, function creation or the call frame to ES5.

## One turn and every finite prefix

[ParsedFor.reaches](JSourceForFlowMachine.lean) exhibits a finite
sequence of VM transitions from the call to the loop. Each subsequent
[aligned step](JSourceForFlowAlignment.lean) has at least one actual VM
transition followed by a finite trace and a full derivation of the
corresponding JSCert turn. Both return to the same loop head and leave
their respective stores unchanged. The VM continuation stack is tracked
separately, including the next pending return.

For every natural number of turns the same entry and initial stack
support the corresponding prefix. The machine has an infinite path
and exhausts every finite budget. The corrected JSCert relation has
[an infinite iteration trace](source-for-spin.md) and no finite output.
Budget exhaustion is a consequence of the machine path.

## Replay

The [inventory](source_for_flow.py) checks 17 public theorems. The rules
job builds the parser and machine dependencies in its fresh import
directory, sharing byte-identical pinned modules. The independent
programs job builds them as part of the full current graph.
[The combined audit](combine.sh) checks each machine dependency,
including its digest and build origin, against the programs ledger.
