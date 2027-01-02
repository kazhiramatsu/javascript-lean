# Verify a small npm package or its emitted JavaScript

Run these commands from the repository root with the pinned Lean toolchain
and Rust installed. The examples include generated JavaScript, so the
verification steps do not need npm or a bundler.

| Question | Command | Contract source |
| --- | --- | --- |
| Does a single output file meet its specification? | `artifact verify` | One contract file naming every emitted function |
| Does the whole package meet its specification? | `package verify` | A file next to each JavaScript source |
| Does one output preserve a public entry point of this package? | `package verify --emitted` | Only the package contracts |

## Check a single file

```sh
dir=examples/npm/emitted
./js-proof artifact verify "$dir/share.mjs" "$dir/share.contract.json"
```

[The input](typescript/share.ts) uses TypeScript annotations. The proof reads
[the emitted module](emitted/share.mjs) and [its contract](emitted/share.contract.json).
It covers both the private arrow function and its public caller. It proves
the result for every BigInt, including zero, under the modeled semantics.
Changing the TypeScript file alone has no effect on this proof. Rebuild it
before checking new code.

## Read a counterexample

```sh
./js-proof artifact verify examples/npm/failing/calls.mjs \
  examples/npm/failing/calls.contract.json --human
```

This command exits with 1. The first call satisfies the requirement on
every input. The second violates it when `total` receives `0n`.

```text
error[call-precondition]  divide(0n) violates the argument contract
  --> examples/npm/failing/calls.mjs:6:23
   |
 6 |   return divide(1n) + divide(x);
   |                       ~~~~~~~~~  requires x !== 0n
  --> examples/npm/failing/calls.contract.json:9:14
   |
 9 |       "pre": ["ne","$x","0n"],
   |              ~~~~~~~~~~~~~~~~  required by this precondition
   = input  total(0n)
   = calls  total → divide
   = help  Handle the case where x === 0n before calling divide.
```

The [contract](failing/calls.contract.json) asks for `42n` at zero. One
repair is to return `divide(1n) + (x && divide(x))`. The second call then
runs only if `x` is nonzero. [The site proof](../../lean/LinkedLocation.lean)
follows the checked input through the call stack. Matching a function name
in the text would select the wrong call in this example.

For a result mismatch the diagnostic shows the input and, when available,
the expected and observed return value or exception. It highlights the
returned expression when its range can be located unambiguously.
If only the function can be identified, the diagnostic points to its
declaration. A step limit or unsupported construct cannot establish a
counterexample. A failure in an internal function does not, by itself,
provide an input reaching it from an exported function. Check
`violationFromEntry` in the JSON report.

Terminal output is in English. Use `--human` to keep excerpts when
redirecting output or `--json` for the complete structured report.
Human-readable errors go to standard error. Use `--lean-details` to
inspect internal proof failures. Editor integrations can use the
`diagnostics` array. The `primary` and optional `related` ranges use
zero-based UTF-8 byte offsets and one-based line and UTF-16 column
numbers. All end positions are exclusive. Tabs, cropping and printed
underlines affect display only. The [VS Code extension](../../editors/vscode)
links each call to the matching condition. For a failure inside a helper,
`callers` lists the earlier calls still on the stack from the entry point
inward. Each item includes the caller, target, label and source `location`.
The failing call appears only in `primary`. An earlier call that already
returned has no link, even if it has the same name and arguments.

## Verify all declared public routes

```sh
./js-proof package verify examples/npm/guarded --json
```

The [manifest](guarded/package.json) exposes two paths. The root binds
`default` and `ratio` to the same function. The `./share` route exposes
`perShare`. The proof covers three modules, three functions, three
public names, two distinct public functions and two resolved imports.
The exported functions accept every value of the specified argument
kinds at the specified arity. A private function can require more.
Here [the internal division](guarded/internal/math.mjs.contract.json)
requires a nonzero divisor. Its caller checks that condition.

Each `.js` or `.mjs` file has an adjacent `<filename>.contract.json`
including the extension in the filename. Contract names refer to local
declarations. For [the price calculation](quote/index.js.contract.json),
`["add",["sub",["mul","$unit","$count"],"4n"],"2n"]` specifies the result
of multiplying two BigInts, subtracting four and then adding two. The
contract vocabulary also includes Boolean literals, `ne`, `if` and
`truncDiv`. Each function must have a nonempty admitted domain.

## Compare the package with its emitted file

```sh
work=$(mktemp -d)
./js-proof package verify examples/npm/guarded \
  --emitted examples/npm/emitted/ratio.mjs --bundle "$work/proof" --json
./js-proof package replay "$work/proof" --source examples/npm/guarded \
  --emitted examples/npm/emitted/ratio.mjs --json
./js-proof package verify examples/npm/quote --emitted examples/npm/emitted/quote.mjs
```

The first command checks the package, then compares the selected public
route (default `.`) with the output. Select another declared key with
`--subpath`. There is no second contract to weaken. In this example
two input modules both define `split`. The emitted functions are
`split` and `split2`. The verifier checks the public names, every
binding and the bodies after resolving calls. The
[execution proof](../../lean/PackageRenameExec.lean) transports steps,
call histories and completions in both directions, including exceptions.
The JSON report records `emitted.bindings`, `emitted.equivalent` and
`emitted.contractsProved` separately.

The comparison matches each output function to exactly one retained
declaration. The package proof still checks every source function.
Parameters and local constants may be renamed.
The [binding proof](../../lean/PackageRenameSyntax.lean) checks every read
against the matching declaration, including references in previously
suspended calls. It rejects a substitution that captures a variable or
changes which parameter supplies its value.

```sh
./js-proof package verify examples/npm/quote --emitted examples/npm/emitted/quote-renamed.mjs
```

Here `unit`, `count` and `gross` become `t`, `o` and `s` respectively.
Replacing `return s - 4n + 2n` with `return o - 4n + 2n` would use the
quantity instead of the subtotal. The diagnostic points to `o` in the
output and to `gross` in the package. Inlining, changing the argument
order or rewriting an expression can leave this comparison unproved.
A failed alignment does not establish different behavior. You can still
check the output independently with `artifact verify`.

### Check an output with unused functions removed

```sh
./js-proof package verify examples/npm/guarded --subpath ./share \
  --emitted examples/npm/emitted/per-share.mjs --json
```

The [output](emitted/per-share.mjs) contains two functions. The source
package has three. The report lists `index.js::split` in `emitted.omitted`.
This function is public on `.`, but the selected `./share` route never
calls it. The claim about the output covers only `./share`. Replaying
still checks the original proof for all three functions.

The [reachability check](../../lean/PackagePruneReach.lean) starts at
every public name of the selected route. It follows calls in arguments,
initializers and both branches of conditionals. No function reached
this way may be removed. Additional private helpers can remain if
their callees remain too. The [preservation proof](../../lean/PackagePruneExec.lean)
checks executions, exceptions and call histories for any argument
list. This relies on the absence of top-level effects in this grammar.

## Save and replay a proof

`--bundle` writes proof evidence to a new directory. Replaying without
`--source` checks the embedded snapshot only. Supplying the current
paths compares the original manifest, sources, contracts and any
paired output with those exact bytes before checking the evidence.
Standalone output accepts the analogous commands
`artifact verify OUTPUT CONTRACT --bundle DIR` and
`artifact replay DIR --source OUTPUT CONTRACT`.

## Input boundary

* Use a small distribution directory. The verifier reads it directly,
  without installing dependencies, executing scripts or interpreting
  npm pack filters. It skips `.git` and `node_modules`. An unreferenced
  JavaScript file, orphan contract, symlink, nested package or unsupported
  executable input prevents a successful check.
* The loader uses a restricted subset of
  [Node package entry points](https://nodejs.org/api/packages.html#package-entry-points).
  Provide a nonempty package name, `"type": "module"` and a literal
  `exports` target or map of subpath keys to relative files.
  Use [explicit file extensions](https://nodejs.org/api/esm.html#mandatory-file-extensions)
  and named relative imports. The profile excludes package imports,
  conditional exports, patterns, external runtime dependencies and
  [package executables](https://docs.npmjs.com/cli/v11/configuring-npm/package-json#bin).
* The supported source language includes strict, acyclic functions and
  arrow bindings, local constants, a return expression, export aliases,
  primitive BigInts and booleans. An artifact must be self-contained.
  The checker does not implement arbitrary top-level effects, reflection,
  constructors, runtime loaders or every syntax a bundler can produce.
* Each input is limited to 64 KiB. The encoded graph and certificate
  have separate 1 MiB limits. The Lean reader accepts a restricted JSON
  vocabulary. Small, readable output is the easiest starting point.
* Exit 0 means the requested verification succeeded. Exit 1 reports a
  checked counterexample. Exit 2 covers incomplete proofs, unsupported
  inputs and errors. These proofs are relative to the modeled semantics.
  They do not certify arbitrary compiler transformations or Node.js itself.

## Reproduce the bundled examples

The checked-in outputs were generated from the repository root. Send a
fresh build to a temporary file and compare the exact bytes.

```sh
work=$(mktemp -d)
npx --yes esbuild@0.28.2 examples/npm/guarded/index.js \
  --bundle --platform=neutral --format=esm --target=es2022 > "$work/ratio.mjs"
./js-proof package verify examples/npm/guarded --emitted "$work/ratio.mjs"
```

Build `per-share.mjs` using `examples/npm/guarded/src/share.mjs` as the
entry with the same flags plus `--minify-identifiers`.

Adding `--minify-identifiers` to the two JavaScript builds produces
the `ratio-renamed.mjs` and `quote-renamed.mjs` examples. Use the same
unminified flags with `examples/npm/quote/index.js` and
`examples/npm/typescript/share.ts` for `quote.mjs` and `share.mjs`.
