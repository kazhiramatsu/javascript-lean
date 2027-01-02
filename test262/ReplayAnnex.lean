import ReplayBasis
import Test262AnnexRealm
import Test262AnnexResolution
import Test262AnnexProperty
import Test262AnnexOverwrite
import Test262AnnexClosure
import Test262AnnexBinding
import Test262AnnexConflict
import Test262AnnexEval
import Test262AnnexLabel
import Test262AnnexForIn
import Test262AnnexCatch
import FlowAnnexEvalFile
import FlowAnnexConflictFile
import FlowAnnexBindingFile
import FlowAnnexPropertyFile
import FlowAnnexClosureFile
import FlowAnnexOverwriteFile
import FlowAnnexRealmFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexEval.lex body | throwError "unsupported Annex B eval publication token"
  let some p := AnnexEval.parse ts | throwError "invalid Annex B eval publication test syntax"
  return Lean.toExpr (ts,p)


elab "annexLabel%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexLabel.lex body | throwError "unsupported Annex B labelled declaration token"
  let some p := AnnexLabel.parse ts | throwError "invalid Annex B labelled declaration test syntax"
  return Lean.toExpr (ts,p)

elab "annexForIn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexForIn.lex body | throwError "unsupported Annex B for-in initializer token"
  let some p := AnnexForIn.parse ts | throwError "invalid Annex B for-in initializer test syntax"
  return Lean.toExpr (ts,p)

elab "annexCatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexCatch.lex body | throwError "unsupported Annex B catch variable token"
  let some p := AnnexCatch.parse ts | throwError "invalid Annex B catch variable test syntax"
  return Lean.toExpr (ts,p)

elab "annexConflict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexConflict.lex body | throwError "unsupported Annex B eval conflict token"
  let some p := AnnexConflict.parse ts | throwError "invalid Annex B eval conflict test syntax"
  return Lean.toExpr (ts,p)

elab "annexBinding%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexBinding.lex body | throwError "unsupported Annex B eval variable token"
  let some p := AnnexBinding.parse ts | throwError "invalid Annex B eval variable test syntax"
  return Lean.toExpr (ts,p)

elab "annexClosure%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexClosure.lex body | throwError "unsupported Annex B closure token"
  let some p := AnnexClosure.parse ts | throwError "invalid Annex B closure test syntax"
  return Lean.toExpr (ts,p)

elab "annexOverwrite%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexOverwrite.lex body | throwError "unsupported Annex B global overwrite token"
  let some p := AnnexOverwrite.parse ts | throwError "invalid Annex B global overwrite test syntax"
  return Lean.toExpr (ts,p)

elab "annexProperty%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexProperty.lex body | throwError "unsupported Annex B global property token"
  let some p := AnnexProperty.parse ts | throwError "invalid Annex B global property test syntax"
  return Lean.toExpr (ts,p)

elab "annexResolution%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexResolution.lex body | throwError "unsupported Annex B direct eval resolution token"
  let some p := AnnexResolution.parse ts | throwError "invalid Annex B direct eval resolution test syntax"
  return Lean.toExpr (ts,p)

elab "annexRealm%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexRealm.lex body | throwError "unsupported Annex B cross-Script binding token"
  let some p := AnnexRealm.parse ts | throwError "invalid Annex B cross-Script binding test syntax"
  return Lean.toExpr (ts,p)
