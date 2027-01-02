# JavaScript Lean for VS Code

Run `JavaScript Lean: Check This JavaScript File` on a saved `.js` or `.mjs`
file. For a small ESM package use `JavaScript Lean: Check This Package` in a file
under its `package.json`. Hover over the underline to read the failing input
and the required condition. Open **Problems** to jump from the call to the
condition in the contract. A counterexample has error severity. Inconclusive
proofs and unsupported syntax have warning severity. The contract receives
an informational reference.

Install the VSIX from the GitHub Actions editor job with **Extensions → Install
from VSIX**. Install the toolchain named by the repository's `lean-toolchain`.
Set `javascript-lean.executable` in user settings to the absolute path of
the repository's `js-proof` launcher or its built executable. By default
the extension looks for `js-proof` on PATH. Messages use English in every locale. Verification requires a trusted local workspace.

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

A bundled file is underlined in its own coordinates. The extension does
not map the result back to a pre-transformation TypeScript file.

[Examples, scope and CLI instructions](https://github.com/kazhiramatsu/javascript-lean/tree/main/examples/npm)
