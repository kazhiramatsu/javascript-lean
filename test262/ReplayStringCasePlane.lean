import ReplayBasis
import Test262StringCasePlane

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

namespace JsProof.Test262.StringCasePlaneReplay
open Lean

-- Only annotation text goes into the proof term. Expected values are
-- reconstructed by StringCasePlane.source. The driver must compare the
-- echo of that term to the entire raw Script, including all annotations.
elab "stringCasePlaneSnapshot%" filename:str : term => do
  let raw ← IO.FS.readFile (filename.getString ++ ".raw")
  let header ← IO.FS.readFile (filename.getString ++ ".header")
  let body ← IO.FS.readFile (filename.getString ++ ".body")
  unless raw == header ++ body do throwError "case table source boundary"
  let some payload := StringCasePlane.annotations body | throwError "case table framing"
  return mkApp (mkConst ``StringCasePlane.unpack) (mkStrLit payload)

end JsProof.Test262.StringCasePlaneReplay
