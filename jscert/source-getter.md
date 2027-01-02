# Inherited accessor reads

An ordinary `Get` searches for a descriptor on the prototype chain.
An inherited accessor uses the original receiver as `this`. For example,
with `Object.prototype.valueOf` as the getter, the last two reads below
must return distinct objects.

```js
const parent = {};
Object.defineProperty(parent, key, {
  get: Object.prototype.valueOf,
  configurable: true,
  enumerable: true
});
const child = Object.create(parent);
child[key] === child;
parent[key] === parent;
```

The example illustrates the heap and the two reads. The theorem starts
at the internal `spec_object_get` judgment. It builds a typed heap by
allocating the holder, installing a descriptor and allocating the child.
[Receiver expressions](source-receiver.md) continue through a member read
as a statement. Neither result parses this example or gives a general implementation of
`Object.create` or `Object.defineProperty`.

## Composition rule

The call rules preserve any well-formed argument sequence through
method selection and built-in dispatch. The getter rules specialize
them to the empty list. The same call rules cover a setter receiving
the assigned value as its only argument.

[Accessor.iff](JSourceGetterPath.lean) takes an
[Inherited.Path](JSourceGetOnlyLayer.lean), a valid UTF-16 key, its typed
representation and the ordinary `[[Get]]` slot. For each candidate output
the repaired judgment is equivalent to the following condition.

* An absent getter requires a normal `undefined` with unchanged state.
  A present setter alone cannot trigger a call.
* A present getter requires an execution of the exact `spec_call` child
  with the receiver, an empty argument list and that same output. This
  retains exceptions and writes produced by the call. Existence of a
  derivation for arbitrary user functions is an obligation of the caller.

[Accessor.dispatch](JSourceGetterCall.lean) reads the actual call slot.
Missing call slots have no such derivation. [Accessor.builtin_call](JSourceGetterPrealloc.lean)
reduces a native entry to its preallocated body. Selectors retain all
alternatives of the covered heads. Inversion excludes competing rules
using the recorded payload and the guards of the selected constructor.

## Closed examples

For each valid name the proofs construct an execution in both the typed
reference and the repaired relation. The converse, including uniqueness
of output, applies to the repaired relation.

| Descriptor on the parent | Result of a read on the child | Lean evidence |
|---|---|---|
| Setter only | Normal `undefined`, unchanged heap | [setter_only](JSourceGetterDenied.lean) |
| ES5 strict thrower in both positions | Fresh `TypeError` at allocation 3. All old objects and the environment survive. | [denied](JSourceGetterDenied.lean) |
| `Object.prototype.valueOf` getter | The child at allocation 2. Reading on the parent instead returns allocation 1. | [child_get and holder_get](JSourceGetterReceiver.lean) |

The first two descriptors use the native thrower at location 73.
[restricted_value](JSourceGetterDenied.lean) checks the descriptor built
for strict access. The proof does not assume that the holder is an
arguments object. [value_layout](JSourceGetterValue.lean) identifies
the initial object at location 66 and [returns_this](JSourceGetterThis.lean)
uses the object branch of `ToObject` to recover the receiver.

## Independent object rules

[Example.measured](JSourceGetterObservation.lean) executes the pinned
Test262 `Objects.get` on a four-object graph. It records the called
function, receiver and arguments. The model represents a native type
error by a completion tag. [Example.agreement](JSourceGetterAgreement.lean)
maps that tag to the concrete throw with allocation and maps the child
back to its source address. It proves equivalence for each possible
source output. [Example.produced](JSourceGetterAgreement.lean) supplies
the existence witness. The comparison covers these three graphs and
their listed call semantics. It does not assert equivalence of all
heaps, model the internal slots of a proxy or add new Test262 files.

The rules job regenerates the selectors from `source_getter.py` and
compares [87 declarations](JSourceGetterAudit.lean) with the kernel audit.
