import Test262FunctionReturnPairs

/-!
Source grammar for extra argument reads and resolving method or local calls. A late eval remains in the syntax even when the earlier missing reference prevents its execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure declare)
open FunctionNew (Form)
open GeneratorMeta (ascii)
open ForInGuard (ne)

namespace Read

def naturalAssign (x : String) : Reader Nat := fun ts => do
  let (v,ts) ← numberToken (← take [.word x,.eq] ts)
  pure (v,← take [.semi] ts)

def tenth (x : String) : Reader Globals.Tenth := fun ts => do
  let ⟨.tenths a b,_⟩::ts ← take [.word x,.eq] ts | none
  guard (b < 10)
  pure (⟨a,b⟩,← take [.semi] ts)

def fields (form : Form) : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "__VOLUME",.comma,.word "__RED",.comma,.word "__ID",
    .comma,.word "__BOTTOM",.comma,.word "__TOP",.comma,.word "__LEFT",.comma] ts
  let ts ← if form = .expression then take [.word "__FACTORY",.comma] ts else pure ts
  let ts ← take [.word "color",.comma,.word "bottom",.comma,.word "left",.comma,.word "__device",.semi] ts
  let (v,ts) ← naturalAssign "__VOLUME" ts
  let (r,ts) ← textAssign "__RED" ts
  let (i,ts) ← naturalAssign "__ID" ts
  let (b,ts) ← tenth "__BOTTOM" ts
  let (t,ts) ← tenth "__TOP" ts
  let (l,ts) ← tenth "__LEFT" ts
  let ts ← match form with
    | .expression => take [.word "__FACTORY",.eq,.word "function"] ts
    | .declaration => take [.word "function",.word "__FACTORY"] ts
  let ts ← take [.lp,.word "arg1",.comma,.word "arg2",.rp,.lc,
    .word "this",.dot,.word "volume",.eq,.word "__VOLUME",.semi,
    .word "color",.eq,.word "__RED",.semi,
    .word "this",.dot,.word "id",.eq,.word "arg1",.semi,
    .word "bottom",.eq,.word "arg2",.semi,
    .word "this",.dot,.word "top",.eq,.word "arguments",.lb,.number 2,.rb,.semi,
    .word "left",.eq,.word "arguments",.lb,.number 3,.rb,.semi,.rc,.semi] ts
  let ts ← take [.word "__device",.eq,.word "new",.word "__FACTORY",.lp,.word "__ID",.comma,
    .word "__BOTTOM",.comma,.word "__TOP",.comma,.word "__LEFT",.rp,.semi] ts
  let ts ← guardField "__device" "color" "undefined" ts
  let ts ← guardField "__device" "volume" "__VOLUME" ts
  let ts ← guardField "__device" "bottom" "undefined" ts
  let ts ← guardField "__device" "id" "__ID" ts
  let ts ← guardField "__device" "left" "undefined" ts
  let ts ← guardField "__device" "top" "__TOP" ts
  pure (.fields form ⟨v,r,i,b,t,l⟩,ts)

def assignedMethod : Reader Nat := fun ts => do
  let ts ← take [.word "this",.dot,.word "func",.eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  let (n,ts) ← numberToken (← tight ts)
  let ts ← take [.semi,.rc] ts
  pure (n,← AsyncFromSync.finish ts)

def call (member : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "this",.dot,.word "id",.eq] ts
  let ts ← if member then take [.word "this",.dot] ts else pure ts
  take [.word "func",.lp,.rp,.semi] ts

def route : Reader Factory.Route := fun ts => do
  let ts ← take [.word "function",.word "FACTORY",.lp,.rp,.lc,
    .word "this",.dot,.word "id",.eq,.number 0,.semi] ts
  if let some (n,ts) := assignedMethod ts then
    pure (.assigned n,← call true ts)
  else if let some (s,ts) := evalStmt ts then
    pure (.direct s,← call false ts)
  else if let some ts := call true ts then
    if let some (s,ts) := functionText ts then pure (.hidden s,ts)
    else
      let (n,ts) ← assignedMethod ts
      pure (.absent n,ts)
  else
    let ts ← call false ts
    if let some (s,ts) := functionText ts then pure (.localCall s,ts)
    else
      let (s,ts) ← evalStmt ts
      pure (.beforeEval s,ts)

def noError (extra : L) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  take [.rc] (← failure extra ts)

def expectedError (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.word "e",
    .word "instanceof",.word "Test262Error",.rp,.word "throw"] (← failure [] ts)
  take [.word "e",.semi,.rc] (← tight ts)

def factory : Reader Program := fun ts => do
  let (path,ts) ← route ts
  let ts ← take [.rc,.word "try",.lc,.word "var",.word "obj",.eq,.word "new",
    .word "FACTORY",.lp,.rp,.semi] ts
  let guardId := fun ts => do
    let ts ← noError [.plus,.word "e"] ts
    take [.word "if",.lp,.word "obj",.dot,.word "id",ne] ts
  let diag : L := [.plus,.word "obj",.dot,.word "id"]
  match path with
  | .absent n => pure (.absent n,← expectedError ts)
  | .hidden s => pure (.hidden s,← expectedError ts)
  | .beforeEval s => pure (.beforeEval s,← expectedError ts)
  | .direct s => pure (.direct s,← noError [] ts)
  | .assigned n =>
    let (expected,ts) ← numberToken (← guardId ts)
    pure (.assigned n expected,← guardEnd diag ts)
  | .localCall s =>
    let (expected,ts) ← textToken (← guardId ts)
    pure (.localCall s expected,← guardEnd diag ts)

end Read

end JsProof.Test262.FunctionReturn
