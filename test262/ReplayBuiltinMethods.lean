import ReplayBasis
import Test262AtomicsMetadata
import Test262EditionMetadata
import Test262MethodBuiltin
import FlowTemporalPropertyEdition
import FlowTemporalPropertyAtomics

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "methodBuiltinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodBuiltin.lexAll body | throwError "unsupported methodBuiltin token"
  let some p := MethodBuiltin.parse ts | throwError "unsupported methodBuiltin script"
  return Lean.toExpr (ts,p)

elab "methodBuiltin26Snapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodBuiltin.lexAll body | throwError "unsupported methodBuiltin26 token"
  let some p := MethodBuiltin.parse ts | throwError "unsupported methodBuiltin26 script"
  return Lean.toExpr (ts,p)

elab "editionMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EditionMetadata.lexAll body | throwError "unsupported editionMetadata token"
  let some p := EditionMetadata.parse ts | throwError "unsupported editionMetadata program"
  return Lean.toExpr (ts,p)

elab "atomicsMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicsMetadata.lexAll body | throwError "unsupported atomicsMetadata token"
  let some p := AtomicsMetadata.parse ts | throwError "unsupported atomicsMetadata program"
  return Lean.toExpr (ts,p)
