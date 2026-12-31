import ReplayBasis
import Test262ArgumentIsolationReplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "argumentIsolationSnapshot%" stem:str raw:ident hdr:ident body:ident
    trace:ident binding:ident comment:ident : term => do
  let raw ← Lean.Elab.Term.elabTerm raw none
  let hdr ← Lean.Elab.Term.elabTerm hdr none
  let body ← Lean.Elab.Term.elabTerm body none
  let trace ← Lean.Elab.Term.elabTerm trace none
  let binding ← Lean.Elab.Term.elabTerm binding none
  let comment ← Lean.Elab.Term.elabTerm comment none
  ArgumentIsolation.Replay.certificate stem.getString raw hdr body trace binding comment
