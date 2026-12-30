import ReplayBasis
import Test262IntlRoundInput
import Test262IntlLocaleCut

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlRoundInputSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRoundInput.lexAll body | throwError "unsupported intlRoundInput token"
  let some p := IntlRoundInput.parse ts | throwError "unsupported intlRoundInput script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))


namespace IntlRoundInputCuts

open Lean Meta IntlLocaleCut

structure Boundary where
  before : String
  line : Bool
  steps : Nat
  tokens : IntlRoundInput.Tokens

/-- This only suggests cuts. The kernel checks all boundaries with the full
    suffix and the final certificate has the original unsliced lexer type. -/
def certify (s : String) : MetaM Expr := do
  let lexer := mkConst ``IntlRoundInput.next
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
      let some (part,more) := IntlRoundInput.next state c cs | throwError "unsupported locale token"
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
  let mut rest : IntlRoundInput.Tokens := []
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

end IntlRoundInputCuts

elab "intlRoundInputLex%" filename:str : term => do
  IntlRoundInputCuts.certify (← IO.FS.readFile filename.getString)

namespace IntlRoundInputGroups
open Lean Meta IntlRoundInput

def all (xs : List Group) := xs.all Group.check
def legal (p : Program) := !p.groups.isEmpty && decide (p.groups.length ≤ JsProof.Objects.Arrays.maxLength)

theorem cons (g : Group) (gs : List Group) (first : g.check = true) (more : all gs = true) :
    all (g::gs) = true := Bool.and_eq_true_iff.mpr ⟨first,more⟩

theorem finish (p : Program) (ok : legal p = true) (done : all p.groups = true) :
    verify p = true := Bool.and_eq_true_iff.mpr ⟨ok,done⟩

def equation (lhs : Expr) : MetaM Expr := do
  let rhs := toExpr true
  return mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))

def checked (p : Program) : MetaM Expr := do
  let mut tail : List Group := []
  let mut proof ← equation (mkApp (mkConst ``all) (toExpr tail))
  for g in p.groups.reverse do
    let next := ShareCommon.shareCommon (toExpr g)
    let suffix := ShareCommon.shareCommon (toExpr tail)
    let first ← equation (mkApp (mkConst ``Group.check) next)
    let combined := mkApp4 (mkConst ``cons) next suffix first proof
    tail := g::tail
    let lhs := mkApp (mkConst ``all) (ShareCommon.shareCommon (toExpr tail))
    proof := mkConst (← mkAuxLemma [] (← mkEq lhs (toExpr true)) combined)
  let input := ShareCommon.shareCommon (toExpr p)
  let size ← equation (mkApp (mkConst ``legal) input)
  return mkApp3 (mkConst ``finish) input size proof

end IntlRoundInputGroups

elab "intlRoundInputGroups%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRoundInput.lexAll body | throwError "unsupported intlRoundInput token"
  let some p := IntlRoundInput.parse ts | throwError "unsupported intlRoundInput script"
  IntlRoundInputGroups.checked p
