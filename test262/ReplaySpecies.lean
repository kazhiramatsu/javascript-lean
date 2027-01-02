import ReplayBasis
import JModelArrayCaptureFile
import JModelArrayProbeFile
import JModelArraySpeciesFile
import Test262SpeciesCapture
import Test262SpeciesProbe
import Test262SpeciesEditProperty
import Test262SpeciesEdit
import Test262SpeciesProperty
import Test262Species
import FlowClassSpeciesEditFile
import FlowClassSpeciesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "speciesCaptureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpeciesCaptures.lexAll body | throwError "unsupported token"
  let some ss := SpeciesCaptures.parse ts | throwError "unsupported array species capture script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "speciesProbeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpeciesProbes.lexAll body | throwError "unsupported token"
  let some ss := SpeciesProbes.parse ts | throwError "unsupported array species probe script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "speciesEditPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpeciesEditProperties.lexAll body | throwError "unsupported token"
  let some ss := SpeciesEditProperties.parse ts | throwError "unsupported array species property program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "speciesEditSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpeciesEdits.lexAll body | throwError "unsupported token"
  let some ss := (SpeciesEdits.parse false ts <|> SpeciesEdits.parse true ts) |
    throwError "unsupported array species edit program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "speciesPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpeciesProperties.lexAll body | throwError "unsupported token"
  let some ss := SpeciesProperties.parse ts | throwError "unsupported array species property program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "speciesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpeciesScripts.lexAll body | throwError "unsupported token"
  let some ss := (SpeciesScripts.parse false ts <|> SpeciesScripts.parse true ts) |
    throwError "unsupported array species program"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,AccessorScan.first a,AccessorScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
