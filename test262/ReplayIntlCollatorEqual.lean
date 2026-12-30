import ReplayBasis
import Test262IntlCollatorEqual
import Test262IntlLocaleCut

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlCollatorEqualSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCollatorEqual.lexAll body | throwError "unsupported intlCollatorEqual token"
  let some p := IntlCollatorEqual.parse ts | throwError "unsupported intlCollatorEqual script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))


namespace IntlCollatorEqualCuts

open Lean Meta IntlLocaleCut

structure Boundary where
  before : String
  line : Bool
  steps : Nat
  tokens : IntlCollatorEqual.Tokens

/-- This only suggests cuts. The kernel checks all boundaries with the full
    suffix and the final certificate has the original unsliced lexer type. -/
def certify (s : String) : MetaM Expr := do
  let lexer := mkConst ``IntlCollatorEqual.next
  let mut raw := s
  let mut line := false
  let mut segments : List Boundary := []
  let mut fuel := s.utf8ByteSize+1
  while !raw.isEmpty do
    let mut bytes := JsProof.bytes raw
    let mut state := line
    let mut tokens := []
    let mut n := 0
    for _ in [:96] do
      let c::cs := bytes | break
      let some (part,more) := IntlCollatorEqual.next state c cs | throwError "unsupported locale token"
      tokens := part.emit state tokens
      state := part.after
      bytes := more
      n := n+1
    let some suffix := String.fromUTF8? ⟨(bytes.map (fun c => c.toNat.toUInt8)).toArray⟩
      | throwError "invalid suffix"
    unless n ≤ fuel && suffix.utf8ByteSize < raw.utf8ByteSize do
      throwError "invalid locale cut"
    segments := ⟨raw,line,n,tokens.reverse⟩::segments
    raw := suffix
    line := state
    fuel := fuel-n
  let mut checked := mkApp3 (mkConst ``eof) lexer (toExpr fuel) (toExpr line)
  let mut rest : IntlCollatorEqual.Tokens := []
  for segment in segments do
    let n := toExpr segment.steps
    let before := toExpr segment.before
    let start := toExpr segment.line
    let after := toExpr raw
    let stop := toExpr line
    let chunk := ShareCommon.shareCommon (toExpr segment.tokens)
    let acc := ShareCommon.shareCommon (toExpr rest)
    let lhs := mkApp4 (mkConst ``slice) lexer n start before
    let rhs := mkApp3 (mkConst ``result) stop after chunk
    let block := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
    let joined := mkAppN (mkConst ``IntlLocaleCut.append)
      #[lexer,n,start,before,stop,after,chunk,toExpr fuel,acc,block,checked]
    rest := segment.tokens ++ rest
    fuel := fuel+segment.steps
    line := segment.line
    raw := segment.before
    let ty := mkApp5 (mkConst ``complete) lexer (toExpr fuel) start before
      (ShareCommon.shareCommon (toExpr rest))
    checked := mkConst (← mkAuxLemma [] ty joined)
  return mkApp5 (mkConst ``finish) lexer (toExpr s) (ShareCommon.shareCommon (toExpr rest))
    (← mkEqRefl (toExpr false)) checked

end IntlCollatorEqualCuts

elab "intlCollatorEqualLex%" filename:str : term => do
  IntlCollatorEqualCuts.certify (← IO.FS.readFile filename.getString)


namespace IntlCollatorEqualRows
open Lean Meta

-- A single equality over all Unicode lookups, charCodeAt conversions and
-- hexadecimal uniqueness checks can retain an entire normalization trace.
-- Only concrete row equalities enter the kernel, combined by ordinary theorems.
def verify (p : IntlCollatorEqual.Program) : MetaM Expr := do
  let mut proof := mkConst ``IntlCollatorEqual.Split.nil
  let mut tail : IntlCollatorEqual.Program := []
  for pair in p.reverse do
    let head := toExpr pair
    let raw ← mkEq (mkApp (mkConst ``IntlCollatorEqual.acceptable) head) (toExpr true)
    let checked := mkConst (← mkAuxLemma [] raw (← mkEqRefl (toExpr true)))
    let joined := mkApp4 (mkConst ``IntlCollatorEqual.Split.cons) head (toExpr tail) checked proof
    tail := pair::tail
    proof := mkConst (← mkAuxLemma [] (mkApp (mkConst ``IntlCollatorEqual.Split.done)
      (toExpr tail)) joined)
  return mkApp3 (mkConst ``IntlCollatorEqual.Split.finish) (toExpr p)
    (← mkEqRefl (toExpr false)) proof

end IntlCollatorEqualRows

elab "intlCollatorEqualRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCollatorEqual.lexAll body | throwError "unsupported comparison token"
  let some p := IntlCollatorEqual.parse ts | throwError "unsupported comparison body"
  IntlCollatorEqualRows.verify p
