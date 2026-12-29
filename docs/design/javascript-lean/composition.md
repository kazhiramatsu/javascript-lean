# Composing JavaScript proofs

A script can pass its assertions and still leave a heap that matters to its caller. Two separate proofs can be joined when the first one establishes what the second one needs, in the same state. That state includes effects that occurred before an exception.

## A script with an observable intermediate state

Consider this sequence inside a function with a simple parameter list.

```js
;(function(v, z) {
  delete arguments[0];
  Object.defineProperty(arguments, "0", { value: 19, writable: true, enumerable: true, configurable: true });
  if (v !== 3) { throw new Test262Error("v=" + v); }
  verifyProperty(arguments, "0", { value: 19 });
}(3, 5));
```

In sloppy mode, the parameter and the indexed property initially share a binding. Deletion severs that link. A definition can restore a property with that name and change its value to 19. It cannot reinstate the link. In strict mode there was no link to begin with.

The [source example](../../../tests/Test262ArgumentSequenceTests.lean) starts with this program's bytes. The [replay template](../../../test262/Arguments.lean) makes the same guarantee for **every accepted argument-map script in every required mode**. For any partition of its body into two statement lists, there is a unique intermediate frame. The first list reaches that frame, and the second starts from it. The frame retains the identity of the arguments object, all heap updates and the live parameter map.

The [cut theorem](../../../lean/Test262ArgumentSequence.lean) quantifies over every partition. A link present at the end was present at every earlier cut and had a writable data property after every nonempty prefix. The [detachment theorem](../../../lean/Test262ArgumentDetach.lean) applies to any later sequence of admitted transitions. This permits reasoning about arbitrary intervening statements within that grammar.

## The proof obligations

The [Lean definitions](../../../lean/ObjectContract.lean) use `Action W A` for a computation on state `W` with normal results of type `A`.

```lean
abbrev Action (W A : Type) := W → Option (Completion A × W)
abbrev Post (W A : Type) := Completion A → W → Prop
```

`Triple P x Q` means that for every initial state satisfying `P`, evaluating `x` returns a completion and a final state satisfying `Q`. The postcondition distinguishes a normal result, a TypeError marker and a thrown JavaScript value. A missing result fails the obligation for that input, even when `Q` accepts every completion. The initial state can be a parameter of the contract.

| Rule | Obligation it discharges |
| --- | --- |
| `wp.bind_iff` | The weakest precondition for a sequence requires a supported first action. A normal exit must meet the continuation's precondition. An abrupt exit must already satisfy the final postcondition. |
| `Triple.bind` | Combine existing proofs of the first action and the continuation, checking both abrupt exits. |
| `Triple.frame` | Carry an additional invariant through every exit when a separate proof shows the action preserves it. |
| `Triple.arguments_append` | Split arguments at any point, preserving their evaluated values and order, including spreads. |
| `Triple.call` | Carry the resolved function and receiver through argument evaluation into the call. |
| `Triple.handle` | Check recovery from both kinds of exception in the state at the throw. |
| `Triple.cleanup` | Run a finalizer on every supported exit. Keep the previous result when cleanup succeeds. An exception during cleanup supersedes it. |

For calls, [call_iff](../../../lean/ObjectContractCalls.lean) relates the contract directly to the existing `Dispatched` execution relation. It covers the call target, argument list and invocation in order. [Cleanup](../../../lean/ObjectContractExit.lean) also admits nested finalizers. They run inside out and the last abrupt completion wins.

## Heap effects

* [Ordinary writes](../../../lean/ObjectContractEffects.lean) distinguish the receiver from the lookup base. A committed data write can be read back on the receiver, and searches for other keys retain the same descriptors. This requires a proof that no setter handles the write. An inherited setter may run arbitrary code.
* An exception from a getter or setter preserves the state returned by the accessor. A following normal continuation is skipped. Cleanup runs in that state.
* [Rejected definitions](../../../lean/ObjectContractDefine.lean) on a nonextensible ordinary object keep the effects of converting the property descriptor. With a missing key, `Object.defineProperty` raises a TypeError and `Reflect.defineProperty` returns false. Only the latter executes the value continuation. Both execute cleanup.
* [Executable examples](../../../tests/ObjectContractTests.lean) exercise those distinctions, including a changed receiver, reordered arguments, an interrupted spread sequence and unsupported operations.

## Scope

These rules apply to computations built from the modeled operations. The call and property rules assume the supplied realm and callback implementations meet their contracts. The executable example and argument scripts have a checked route from source. An arbitrary JavaScript file still needs its own parsing, evaluation and contract proofs. No combination of Test262 counts supplies those premises.

The completion type here covers normal values and throws. Control transfer by return, break or continue, suspension and pending jobs require their own representations. The cleanup law assumes filled completion values. The catch client supplies any binding and error-object allocation required by the source. These are Lean rules for clients of the semantics. The existing module verifier retains its documented source fragment.

## References

The rules follow the [ECMA-262 completion conventions](https://tc39.es/ecma262/2025/multipage/notational-conventions.html#sec-returnifabrupt), [call evaluation](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-evaluatecall), [try statement](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-try-statement-runtime-semantics-evaluation) and [arguments exotic objects](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-arguments-exotic-objects). The cleanup design also follows the state and completion passed to [JSCert's run_stat_try](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2197-L2220).
