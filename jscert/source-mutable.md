# Comparing functions with a writable parameter

The following function returns `false` when `x` is truthy. For any falsy
input it returns the input itself. For example, the first call below
returns `undefined`, the second returns the number `0` and the third
returns the Boolean `false`.

```js
export function run(x) {
  for (; x; x = false) { continue; }
  return x;
}

run();
run(0);
run(1);
```

[Param.compare](JSourceMutableDecision.lean) takes two strings. Each input
must contain just one exported function named `run` with one parameter
named `x`. Its body can have any finite sequence of these commands
before a final `return x;`.

* `x = true;` or `x = false;`
* `for (; x; x = false) { }`
* `for (; x; x = false) { continue; }`

Recognition is by the parsed AST. Unsupported syntax or a parse error on
either side gives `none`. A successful comparison yields `some .equivalent`
or `some (.different args)`. The result concerns the returned value and
the caller's state. Private final frames, the number of turns and the
cost of execution may differ.

## Using the proof

The following is a Lean theorem in the JSCert replay environment.
The two bodies differ when called with no arguments. Repeating the
reset loop instead preserves the result on every input.

```lean
import JSourceMutableDecision
open JsProof.JSCert JsProof.JSCert.Source

example (cfg : Concrete.Input) :
    Param.Correct cfg
      "export function run(x) { for (; x; x = false) { continue; } return x; }"
      "export function run(x) { x = false; return x; }"
      (.different []) :=
  Param.correct cfg (by kernel_rfl)
```

[The replayed examples](JSourceMutableExamples.lean) include two
equivalences, two separating calls and a rejected comparison. The checker
reduces the parser and a finite classification. The proof connecting that
classification to arbitrary executions is by induction.

## Inferring and checking contracts

[Param.infer](JSourceMutableSynthesis.lean) maps accepted source to a Flow
module and one contract. The precondition admits every argument list.
The postcondition specifies the exact return value and preserves the
heap. `Param.inferred` turns that computation into the same
[`ModuleResult`](../lean/FlowResult.lean) statement used by the file verifier.
This API is available inside the Lean replay environment.

```lean
import JSourceMutableSynthesis
open JsProof.Flow JsProof.JSCert.Source

example : ModuleResult Param.example (Param.program [.reset true])
    [Param.contract .clear] :=
  (Param.contract_iff Param.parsed _).mpr rfl
```

For a handwritten contract, [Param.module_iff](JSourceMutableModule.lean)
characterizes this statement for any list of contracts. In addition to
binding the source, it requires a single correctly named contract with a
witness satisfying the precondition on an admissible heap. For every
heap, receiver and argument list satisfying the precondition, the
postcondition must hold at the computed result with the same heap.
The proof includes a guarded body execution. Conversely, the result
of an actual call forces that same postcondition.
`Param.incorrect_post` refutes the unconditional constant-false
specification on the first example.

## What the kernel checks

1. [Decode and re-encode](JSourceMutableRead.lean) every accepted statement
   list. [The module recognizer](JSourceMutableAccept.lean) checks the
   signature, test and assignment targets, update and final return.
2. [Create a writable lexical cell](JSourceMutableSlot.lean) over a strict
   context. [The update](JSourceMutableUpdate.lean) runs after both a
   normal body and a matching `continue`. A falsy guard leaves the cell
   untouched. A truthy guard executes one turn and changes it to `false`.
   [A separate proof](JSourceMutableBehavior.lean) covers a true update
   which can sustain an infinite run. The terminating grammar excludes it.
3. [Compose the statement effects](JSourceMutableSequence.lean). Each
   extension carries the JSCert completion value, updated store and
   lexical binding. The [return proof](JSourceMutableReturn.lean) rules
   out all other results of the typed execution judgment.
4. [Run the same commands](JSourceMutableMachine.lean) through the Flow
   evaluator. [A call](JSourceMutableCall.lean) works from any caller
   world with any argument list and restores that world on return.
   [Agreement](JSourceMutableResult.lean) relates all possible returned
   values for a shared first argument. The JSCert side starts at the
   body with a live ES5 value in a matching cell. Module initialization
   and calling conventions are handled on the Flow side.
5. [Reduce the list](JSourceMutableForms.lean) to one of four functions.
   It preserves the input, clears truthy values, or returns a constant
   Boolean. Equal forms are [necessary and sufficient](JSourceMutableCompare.lean)
   for equal return behavior in each semantics. Unequal forms are
   distinguished by a call with no arguments or with `true`. Both
   witnesses admit a real initial typed store. The finite choice of
   witnesses follows from the proof for this grammar.
