import ReplayBasis
import Test262IntlSegmentFields

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSegmentFieldsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSegmentFields.lexAll body | throwError "unsupported intlSegmentFields token"
  let some p := IntlSegmentFields.parse ts | throwError "unsupported intlSegmentFields script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

namespace SegmentFieldsReplay

open Lean Meta IntlSegmentFields.Cut

structure Boundary where
  before : String
  line : Bool
  steps : Nat
  tokens : IntlSegmentFields.Tokens

/-- This only suggests cuts. The kernel checks all boundaries with the full
    suffix and the final certificate has the original unsliced lexer type. -/
def certify (s : String) : MetaM Expr := do
  let mut raw := s
  let mut line := false
  let mut segments : List Boundary := []
  let mut fuel := s.utf8ByteSize+1
  while !raw.isEmpty do
    let mut bytes := JsProof.bytes raw
    let mut state := line
    let mut tokens := []
    let mut n := 0
    for _ in [:60] do
      if 0 < n && raw.utf8ByteSize > bytes.length + 320 then break
      let c::cs := bytes | break
      let some (part,more) := next state c cs | throwError "unsupported segment fields lexeme"
      tokens := part.emit state tokens
      state := part.after
      bytes := more
      n := n+1
    let some suffix := String.fromUTF8? ⟨(bytes.map (fun c => c.toNat.toUInt8)).toArray⟩
      | throwError "invalid suffix"
    unless n ≤ fuel && suffix.utf8ByteSize < raw.utf8ByteSize do
      throwError "invalid segment fields cut"
    segments := ⟨raw,line,n,tokens.reverse⟩::segments
    raw := suffix
    line := state
    fuel := fuel-n
  let mut checked := mkApp2 (mkConst ``eof) (toExpr fuel) (toExpr line)
  let mut rest : IntlSegmentFields.Tokens := []
  for segment in segments do
    let n := toExpr segment.steps
    let before := toExpr segment.before
    let start := toExpr segment.line
    let after := toExpr raw
    let stop := toExpr line
    let chunk := ShareCommon.shareCommon (toExpr segment.tokens)
    let acc := ShareCommon.shareCommon (toExpr rest)
    let lhs := mkApp3 (mkConst ``slice) n start before
    let rhs := mkApp3 (mkConst ``result) stop after chunk
    let block := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
    let joined := mkAppN (mkConst ``IntlSegmentFields.Cut.append)
      #[n,start,before,stop,after,chunk,toExpr fuel,acc,block,checked]
    rest := segment.tokens ++ rest
    fuel := fuel+segment.steps
    line := segment.line
    raw := segment.before
    let ty := mkApp4 (mkConst ``complete) (toExpr fuel) start before
      (ShareCommon.shareCommon (toExpr rest))
    checked := mkConst (← mkAuxLemma [] ty joined)
  return mkApp4 (mkConst ``finish) (toExpr s) (ShareCommon.shareCommon (toExpr rest))
    (← mkEqRefl (toExpr false)) checked

end SegmentFieldsReplay

elab "intlSegmentFieldsLex%" filename:str : term => do
  SegmentFieldsReplay.certify (← IO.FS.readFile filename.getString)
