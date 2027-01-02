# JavaScript Lean for VS Code

Install the VSIX from the GitHub Actions editor job with **Extensions → Install
from VSIX**. Install the toolchain named by the repository's `lean-toolchain`.
Set `javascript-lean.executable` in user settings to the absolute path of
the repository's `js-proof` launcher or its built executable. By default
the extension looks for `js-proof` on PATH. Messages use English in every
locale. Commands require a trusted local workspace and run only when you
choose them. Save the inputs before running a command.

## Parse one file without a contract

Open a saved `.js` or `.mjs` file and choose **JavaScript Lean: Parse This
JavaScript File (Flow)** from the Command Palette. This runs
`js-proof flow parse FILE --json` on that file alone. It ignores adjacent
contracts and never loads a user proof. Success means the strict Flow
module reader accepted the file. It proves no behavior.

For example, try `export function id(x) { const y; return x; }`. The
warning at the semicolon after `y` explains the missing initializer.
Some valid JavaScript also falls outside the supported grammar. If the
reader supplies no position, the extension shows a notification without
an underline. Editing the file clears its diagnostics.

The editor command does not follow imports. To resolve supported named
imports, run [the CLI](https://github.com/kazhiramatsu/javascript-lean/tree/main/examples/flow#find-an-input-error)
with each sibling listed explicitly, for example
`js-proof flow parse entry.mjs --with math.mjs`.

## Check contracts

Run `JavaScript Lean: Check This JavaScript File` on a saved `.js` or `.mjs`
file. For a small ESM package use `JavaScript Lean: Check This Package` in a file
under its `package.json`. Hover over the underline to read the failing input
and the required condition. Open **Problems** to jump from the call to the
condition in the contract. For a nested call, the same entry also links to
each caller, starting at the entry function. Calls that already returned
are left out. A counterexample has error severity. Inconclusive
proofs and unsupported syntax have warning severity. The contract receives
an informational reference.

For a file such as `calls.mjs`, keep one adjacent contract.

| Contract | What is checked |
| --- | --- |
| `calls.contract.json` or `calls.mjs.contract.json` | A self-contained ES module, including supported bundler output |
| `calls.spec.json` | BigInt contracts with optional sibling imports, a map callback or the single-file primitive values profile |
| `calls.descent.json` | The arithmetic progression profile |

For a [callback example](https://github.com/kazhiramatsu/javascript-lean/tree/main/examples/esm/contracts),
open `unsafe-batch.mjs` and run the file command. Follow the underline on
`xs.map(quotient)` to the precondition in `math.spec.json`. The verifier
finds a failing singleton array, `[0n]`. Each named import must refer to a
sibling `.js` or `.mjs` with its own `.spec.json`. Lean checks the entire
set of imported modules. Editing any of them clears the result.

The package command selects the nearest enclosing package inside the
workspace folder. It checks all its supported source and contract files.
The verifier runs on demand and reads the saved inputs. Edits clear the
previous result. Save and run the command again. The extension checks the
reported input hashes before showing a proof or counterexample. It never
runs JavaScript from the package or a user-supplied Lean proof.

To compare a package with a build, open a file in the package and run
`JavaScript Lean: Compare Package with Emitted JavaScript`. Select a public
subpath if prompted, then select the emitted `.js` or `.mjs` file. Keep it
in the same workspace folder and outside the source package. For example,
open `examples/npm/quote/index.js` and select
`examples/npm/emitted/quote-renamed.mjs`. A consistent rename is accepted.
If you change `return s - 4n` to `return o - 4n` in a copy of the output,
the warning highlights `o` and links back to `gross` in `index.js`.
A failed structural comparison leaves equivalence undecided.

Positions refer to the actual JavaScript files and contracts. The extension
does not map the result to pre-transformation TypeScript.

[Examples, scope and CLI instructions](https://github.com/kazhiramatsu/javascript-lean/tree/main/examples/npm)
