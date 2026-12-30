import Test262ReplayFragments
import Test262RegExpBufferTableRows
import Lean.Elab.Term

/-! The untrusted partition tries to keep a complete loop on one
leaf. The kernel checks parsing, execution, table continuity and the
exact full text. Failure to find any split is harmless. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

namespace JsProof.Test262.RegExpBufferTableReplay
open Lean Meta
open Objects.RegExpBuffer (Anchor)
open RegExpBufferTable (Scope)

def partition (body : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut rows : Array String := #[]
  let mut started := false
  let mut depth := 0
  for row in body.splitOn "\n" do
    let text := row.trimAsciiStart
    let loop := text.startsWith "for "
    let table := text.startsWith "var terminators"
    if depth == 0 && (text.startsWith "assert" || loop || table) then
      if started then
        out := out.push (String.intercalate "\n" rows.toList)
        rows := #[]
      started := !table
    if loop then depth := depth + 1
    if text.startsWith "}" then depth := depth - 1
    rows := rows.push row
  return out.push (String.intercalate "\n" rows.toList)

def state (x : Scope) := Lean.ShareCommon.shareCommon (toExpr x)

private def value {α : Type} [ToExpr α] (x : α) := Lean.ShareCommon.shareCommon (toExpr x)

private def equation (f y : Lean.Expr) : MetaM Lean.Expr := do
  let claim ← mkEq f y
  let proof ← mkAuxLemma [] claim (← mkEqRefl y)
  return mkConst proof

private def queries (a : Anchor) (e : Lean.Expr) :
    RegExpBufferTable.Cases → MetaM Lean.Expr
  | [] => mkEqRefl (toExpr true)
  | q :: qs => do
    let first ← equation (mkApp3 (mkConst ``RegExpBufferTable.good) (toExpr a) e (value q))
      (toExpr true)
    let tail ← queries a e qs
    return mkApp6 (mkConst ``RegExpBufferTable.query_row) (toExpr a) e
      (value q) (value qs) first tail

private def rows (f : Lean.Expr) (prove : Lean.Expr → MetaM Lean.Expr) :
    RegExpBufferTable.Table → MetaM Lean.Expr
  | [] => mkEqRefl (toExpr true)
  | x :: xs => do
    let first ← prove (value x)
    let tail ← rows f prove xs
    return mkApp5 (mkConst ``RegExpBufferTable.row) f (value x) (value xs) first tail

private def iteration (a : Anchor) (x y : Scope) (b : RegExpBufferTable.Block) :
    MetaM Lean.Expr := do
  let a' := toExpr a
  match x,b with
  | some xs,.each qs =>
    let bound ← equation (mkApp (mkConst ``RegExpBufferTable.allowed) (value xs)) (toExpr true)
    let f := mkApp2 (mkConst ``RegExpBufferTable.checkEach) a' (value qs)
    let all ← rows f (fun e => queries a (mkApp (mkConst ``RegExpBufferTable.env) e) qs) xs
    return mkApp5 (mkConst ``RegExpBufferTable.each_step) a' (value xs) (value qs) bound all
  | some xs,.pairs s qs =>
    let bound ← equation (mkApp (mkConst ``RegExpBufferTable.allowed) (value xs)) (toExpr true)
    let f := mkApp4 (mkConst ``RegExpBufferTable.checkInner) a' (value s) (value qs) (value xs)
    let outer ← rows f (fun e => do
      let g := mkApp4 (mkConst ``RegExpBufferTable.checkPair) a' (value s) (value qs) e
      rows g (fun h => equation (mkApp g h) (toExpr true)) xs) xs
    return mkApp6 (mkConst ``RegExpBufferTable.pair_step) a' (value xs) (value s)
      (value qs) bound outer
  | _,_ =>
    equation (mkApp3 (mkConst ``RegExpBufferTable.step) a' (state x) (value b)) (value (some y))

private def execute (a : Anchor) (x : Scope) : RegExpBufferTable.Program → MetaM (Scope × Lean.Expr)
  | [] => do return (x,← mkEqRefl (value (some x)))
  | b :: bs => do
    let some y := RegExpBufferTable.step a x b | throwError "failed buffer step"
    let first ← iteration a x y b
    let (z,tail) ← execute a y bs
    return (z,mkAppN (mkConst ``RegExpBufferTable.more)
      #[toExpr a,state x,state y,state z,value b,value bs,first,tail])

private def leaf (a : Anchor) (s : String) (x : Scope) : MetaM (Scope × Lean.Expr) := do
  let some p := RegExpBufferTable.programText s | throwError "unsupported buffer grammar"
  let token := mkStrLit s
  let parse ← equation (mkApp (mkConst ``RegExpBufferTable.programText) token) (value (some p))
  let (t,proof) ← execute a x p
  return (t,mkAppN (mkConst ``RegExpBufferTable.checked_parts)
    #[toExpr a,token,state x,state t,value p,parse,proof])

def assemble (a : Anchor) (parts : Array String) (lo hi : Nat) (x : Scope) :
    Nat → MetaM (String × Scope × Lean.Expr)
  | 0 => throwError "empty buffer assertion segments"
  | fuel+1 => do
    let a' := toExpr a
    if hi ≤ lo + 1 then
      let s := parts[lo]!
      if s.contains "for " then
        let (z,p) ← leaf a s x
        return (s,z,p)
      let some y := RegExpBufferTable.validate a s x |
        throwError "unsupported buffer assertion segment {lo}"
      let raw := mkStrLit s
      let exam := mkApp3 (mkConst ``RegExpBufferTable.validate) a' raw (state x)
      let answer := Lean.ShareCommon.shareCommon (toExpr (some y))
      let eq ← mkEq exam answer
      let proof ← mkAuxLemma [] eq (← mkEqRefl answer)
      return (s,y,mkApp5 (mkConst ``RegExpBufferTable.checked)
        a' raw (state x) (state y) (mkConst proof))
    let mid := (lo + hi) / 2
    let (s,y,p) ← assemble a parts lo mid x fuel
    let (t,z,q) ← assemble a parts mid hi y fuel
    let full := s ++ "\n" ++ t
    let same ← ReplayFragments.joinText s ("\n" ++ t)
    let joined := mkAppN (mkConst ``RegExpBufferTable.combine)
      #[a',mkStrLit s,mkStrLit t,mkStrLit full,state x,state y,state z,p,q,same]
    let goal := mkApp4 (mkConst ``RegExpBufferTable.Segment) a' (mkStrLit full) (state x) (state z)
    let proof ← mkAuxLemma [] goal joined
    return (full,z,mkConst proof)

def prove (a : Anchor) (s : String) : MetaM Lean.Expr := do
  let parts := partition s
  let (full,t,proof) ← assemble a parts 0 parts.size none (parts.size+1)
  return mkApp4 (mkConst ``RegExpBufferTable.complete) (toExpr a) (mkStrLit full) (state t) proof

end JsProof.Test262.RegExpBufferTableReplay
