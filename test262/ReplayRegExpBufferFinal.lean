import ReplayBasis
import Test262RegExpBufferTableReplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpBufferFinalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  RegExpBufferTableReplay.prove .terminal body
