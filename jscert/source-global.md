# Replacing the initial global NaN property

The [descriptor example](source-fields.md) starts at an internal
continuation with known attributes. The following checks start at
`[[DefineOwnProperty]]` with each model's initial heap. The key is
`"NaN"`, the descriptor supplies only a value, and Throw is false.

* [JSourceGlobal.v](JSourceGlobal.v) proves the bindings by traversing
  the writes in `JsInit.v` (lines 135, 171, 653, 712). It derives
  `[[GetOwnProperty]]` and `[[DefineOwnProperty]]` using the rules
  beginning at lines 5016 and 1706 of `JsPrettyRules.v`. For any execution
  context, replacing the initial property with `JsNumber.nan` returns true.
  Replacing it with a different word returns false. Both derivations use the
  explicit hypothesis that the words of positive and negative zero differ.
  Since the quiet NaNs `0x7ff8000000000000` and `0x7ff8000000000001` have
  distinct words, at least one yields a derivation returning false. This
  argument leaves the assigned word of `JsNumber.nan` open. It proves
  existence of a rejecting derivation without assuming source determinism.
* [JSourceGlobal.lean](JSourceGlobal.lean) checks both internal method
  slots and extensibility on object 21 in the concrete ES5 initial state.
  [JSourceGlobalRun.lean](JSourceGlobalRun.lean) derives a true return
  through both dispatches for **every** binary64 NaN. The descriptor
  comparison uses the decoded JavaScript Number. The independent
  ordinary-object update returns the original object, and the included
  descriptor continuation has only the true outcome.

This is a difference at the interface accepting raw binary64 inputs.
The [projection to binary64 words](source-bits.md) explains why the
distinct representations matter. These checks do not produce a script
that selects a particular payload or establish equivalence of a Coq
program and a Lean program.

## Evidence and assumptions

The historical Coq 8.4 job [53112110459](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53112110459)
checked all seven theorems in `JSourceGlobal.v`. Its `global.txt` lists
the dependencies for each proof. The original initial store contains
parameters for constants, global environment location, class and
prototype. Lookup uses TLC extensionality and description principles.
The three final proofs additionally inherit the original
`JsNumber.number_comparable` assumption and the Flocq and Coq reals
dependencies discussed in [the bit projection](source-bits.md).

`python3 source_global.py --check` verifies the Coq names and the Lean
audit inventory. The Lean check imports the execution rules and concrete
state. Each assistant checks its own proof terms. The inventory does not
transfer assumptions or proofs between kernels.
