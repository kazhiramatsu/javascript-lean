import Test262DataViewResizeRead

/-! Edition-boundary diagnostic only. Parse the complete helper-free
metadata scripts, retaining every successful assignment, failure arm,
getter and requested expected value. No filename selects a property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewEdition
open Objects DataViews TypedArrayBrands

abbrev lexAll := DataViewScan.lexAll

inductive Action where
  | declare (value : Option Nat)
  | resize (size : Nat) (changed caught : Option Nat)
  | inspect (getter : Getter) (literal : Option Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  tag : Values.Text
  setup : DataViewResize.Setup
  body : List Action
  deriving Repr, Lean.ToExpr

namespace Parser
open DataViewResize.Parser (Names distinct requested handler header setup)

def declare (n : Names) : Reader (String × Option Nat)
  | .word "var" :: .word id :: .semi :: xs =>
    if distinct [n.buffer,n.view,id] then some ((id,none),xs) else none
  | .word "var" :: .word id :: .gt :: .decimal value :: .semi :: xs => do
    guard (value ≤ 4096)
    guard (distinct [n.buffer,n.view,id])
    return ((id,some value),xs)
  | _ => none

def reassigned (name : Option String) : Reader (Option Nat)
  | .word id :: .gt :: .decimal value :: .semi :: rest => do
    guard (name = some id ∧ value ≤ 4096)
    return (some value,rest)
  | rest => some (none,rest)

def resize (n : Names) (name : Option String) (ts : Tokens) : Option (Action × Tokens) := do
  let (size,xs) ← requested n.buffer ts
  let (yes,xs) ← reassigned name xs
  let rest ← handler (n.buffer :: n.view :: name.toList) xs
  let (no,.rc :: rest) ← reassigned name rest | none
  return (.resize size yes no,rest)

def expected (name : Option String) : Reader (Option Nat)
  | .decimal value :: xs => if value ≤ 4096 then some (some value,xs) else none
  | .word id :: xs => if name = some id then some (none,xs) else none
  | _ => none

def assertion (n : Names) (name : Option String) : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word view ::
      .dot :: .word member :: .comma :: rest => do
    guard (n.view = view)
    let key ← DataViewTable.accessor (.named member)
    guard (key ≠ .buffer)
    let (literal,xs) ← expected name rest
    return (.inspect key literal,← AccessorScripts.Parser.endAssertion xs)
  | _ => none

def body (n : Names) : Nat → Option String → Tokens → Option (List Action)
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,name,ts => do
    match ts with
    | .word "var" :: _ =>
      guard name.isNone
      let ((id,initial),xs) ← declare n ts
      return .declare initial :: (← body n fuel (some id) xs)
    | .word "try" :: _ =>
      let (step,xs) ← resize n name ts
      return step :: (← body n fuel name xs)
    | _ =>
      let (obs,xs) ← assertion n name ts
      return obs :: (← body n fuel name xs)

def program (ts : Tokens) : Option Program := do
  let (tag,xs) ← header ts
  let ((names,alloc),xs) ← setup xs
  return ⟨tag,alloc,← body names 24 none xs⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.DataViewEdition
