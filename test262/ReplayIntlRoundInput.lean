import ReplayBasis
import Test262IntlRoundInput
import Test262IntlRoundMatrix
import Test262IntlRoundMatrixParts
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

open Lean Meta IntlLocaleCut IntlRoundMatrix.Parts

structure Boundary where
  source : String
  line : Bool
  endLine : Bool
  steps : Nat
  tokens : IntlRoundInput.Tokens

/-- Cut before a real LF at a token boundary. The kernel universally quantifies
    the suffix, so the cut cannot hide a longer token. -/
def certify (s : String) : MetaM Expr := do
  let lexer := mkConst ``IntlRoundInput.next
  let mut raw := s
  let mut line := false
  let mut segments : List Boundary := []
  let mut fuel := s.utf8ByteSize+1
  let mut endTokens : IntlRoundInput.Tokens := []
  while !raw.isEmpty do
    let mut bytes := JsProof.bytes raw
    let mut state := line
    let mut tokens := []
    let mut n := 0
    while !bytes.isEmpty do
      let c::cs := bytes | break
      if c == '\n' && n >= 64 then break
      let some (part,more) := IntlRoundInput.next state c cs | throwError "unsupported numeric token"
      tokens := part.emit state tokens
      state := part.after
      bytes := more
      n := n+1
    if bytes.isEmpty then
      endTokens := tokens.reverse
      break
    let '\n'::tail := bytes | throwError "expected line break"
    unless n < fuel do throwError "invalid line cut"
    let some fragment := String.fromUTF8? (raw.toUTF8.extract 0 (raw.utf8ByteSize-bytes.length))
      | throwError "invalid source cut"
    let some suffix := String.fromUTF8? ⟨(tail.map (fun c => c.toNat.toUInt8)).toArray⟩
      | throwError "invalid source tail"
    segments := ⟨fragment,line,state,n,tokens.reverse⟩::segments
    raw := suffix
    line := true
    fuel := fuel-n-1
  let mut body := toExpr raw
  let mut acc := ShareCommon.shareCommon (toExpr endTokens)
  let endType := mkApp5 (mkConst ``complete) lexer (toExpr fuel) (toExpr line) body acc
  let mut checked := mkConst (← mkAuxLemma [] endType (← mkEqRefl (toExpr (some endTokens))))
  for segment in segments do
    let n := toExpr segment.steps
    let front := toExpr segment.source
    let start := toExpr segment.line
    let chunk := ShareCommon.shareCommon (toExpr segment.tokens)
    let prior := mkApp3 (mkConst ``pre) n start front
    let postLine := mkApp2 (mkConst ``post) (toExpr segment.endLine) chunk
    let block := mkConst (← mkAuxLemma [] (← mkEq prior postLine) (← mkEqRefl postLine))
    let joined := mkAppN (mkConst ``IntlRoundMatrix.Parts.extend)
      #[n,start,front,toExpr segment.endLine,body,chunk,toExpr fuel,acc,block,checked]
    fuel := fuel+1+segment.steps
    body := mkApp2 (mkConst ``IntlRoundMatrix.Parts.join) front body
    acc := mkApp2 (mkConst ``IntlRoundMatrix.Parts.prepend) chunk acc
    let ty := mkApp5 (mkConst ``complete) lexer (toExpr fuel) start body acc
    checked := mkConst (← mkAuxLemma [] ty joined)
  let .ok ts := IntlRoundInput.lexAll s | throwError "invalid numeric syntax"
  let out := ShareCommon.shareCommon (toExpr ts)
  let bind := mkConst (← mkAuxLemma [] (← mkEq body (toExpr s)) (← mkEqRefl (toExpr s)))
  let same := mkConst (← mkAuxLemma [] (← mkEq acc out) (← mkEqRefl out))
  return mkAppN (mkConst ``IntlRoundMatrix.Parts.confirm)
    #[toExpr s,body,out,acc,bind,same,← mkEqRefl (toExpr false),checked]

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



elab "intlRoundMatrixSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRoundMatrix.lexAll body | throwError "unsupported intlRoundMatrix token"
  let some p := IntlRoundMatrix.parse ts | throwError "unsupported intlRoundMatrix script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))



namespace IntlRoundMatrixGroups
open Lean Meta IntlRoundMatrix

theorem cons (r : Row) (rs : Program) (spread : spreads r.bag = true)
    (tail : copyAll rs = true) : copyAll (r::rs) = true :=
  Bool.and_eq_true_iff.mpr ⟨spread,tail⟩

theorem finish (p : Program) (ok : header p = true) (copies : copyAll p = true)
    (checked : IntlRoundInput.verify (applyAll p) = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,copies⟩,checked⟩

def checked (p : Program) : MetaM Expr := do
  let mut tail : Program := []
  let mut proof ← IntlRoundInputGroups.equation (mkApp (mkConst ``copyAll) (toExpr tail))
  for r in p.reverse do
    let first := ShareCommon.shareCommon (toExpr r)
    let rest := ShareCommon.shareCommon (toExpr tail)
    let arg := ShareCommon.shareCommon (toExpr r.bag)
    let spread ← IntlRoundInputGroups.equation (mkApp (mkConst ``spreads) arg)
    let done := mkApp4 (mkConst ``cons) first rest spread proof
    tail := r::tail
    let lhs := mkApp (mkConst ``copyAll) (ShareCommon.shareCommon (toExpr tail))
    proof := mkConst (← mkAuxLemma [] (← mkEq lhs (toExpr true)) done)
  let input := ShareCommon.shareCommon (toExpr p)
  let names ← IntlRoundInputGroups.equation (mkApp (mkConst ``header) input)
  let phases ← IntlRoundInputGroups.checked (applyAll p)
  return mkApp4 (mkConst ``finish) input names proof phases

end IntlRoundMatrixGroups

elab "intlRoundMatrixGroups%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRoundMatrix.lexAll body | throwError "unsupported intlRoundMatrix token"
  let some p := IntlRoundMatrix.parse ts | throwError "unsupported intlRoundMatrix script"
  IntlRoundMatrixGroups.checked p
