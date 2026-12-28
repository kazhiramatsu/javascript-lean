import Test262DateBirth

/-!
The return value and getTime must both be asserted after the write.
Capture explicit reassignments of the receiver and read expected times
through Date.UTC or a newly constructed reference instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateSetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (word Tokens Reader take endTest)
open DateGetter.Parser (fields)

inductive Expected where
  | literals (result time : Epoch)
  | staticTime (p : Parts)
  | instance (b : Birth)
  deriving Lean.ToExpr

structure Row where
  reset : Option Birth
  method : Method
  args : List Epoch
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  start : Birth
  rows : List Row
  deriving Lean.ToExpr

namespace Parser

def names (t : Tokens) : Option ((String × Bool) × Tokens) := do
  let t ← take [.word "var"] t
  if let some t := take [.word "expected",.comma,.word "result",.semi] t then
    return (("result",true),t)
  let (x,t) ← word t
  guard (x = "result" ∨ x = "returnValue")
  if let some t := take [.comma,.word "expected",.semi] t then return ((x,true),t)
  return ((x,false),← take [.semi] t)

def expected (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← take [.word "expected",.eq] ts
  if let some (p,t) := utc t then return (.staticTime p,← take [.semi] t)
  let (b,t) ← birth t
  return (.instance b,← take [.dot,.word "getTime",.lp,.rp,.semi] t)

def assertion (slot : List Runtime.Lexeme) (useName : Bool) (ts : Tokens) :
    Option (Option Epoch × Tokens) := do
  let t ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ slot ++ [.comma]) ts
  if useName then
    return (none,← endTest (← take [.word "expected"] t))
  let (.numeric v,t) ← DateGetter.Parser.expected false t | none
  return (some v,← endTest t)

def row (x : String) (named : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let (reset,t) ← if let some t := take [.word "date",.eq] ts then do
      let (b,t) ← birth t
      pure (some b,← take [.semi] t)
    else pure (none,ts)
  let (s,t) ← word (← take [.word x,.eq,.word "date",.dot] t)
  let m ← Method.read s
  let (ns,t) ← fields 4 (← take [.lp] t)
  let t ← take [.semi] t
  let (src,t) ← if named then do
      let (src,t) ← expected t
      pure (some src,t)
    else pure (none,t)
  let (a,t) ← assertion [.word x] named t
  let (b,t) ← assertion [.word "date",.dot,.word "getTime",.lp,.rp] named t
  let result ← match src,a,b with
    | some goal,none,none => some goal
    | none,some u,some v => some (.literals u v)
    | _,_,_ => none
  return (⟨reset,m,ns.map Epoch.finite,result⟩,t)

def rows (x : String) (named : Bool) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (r,t) ← row x named t
    return r::(← rows x named fuel t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← Parser.birth (← take [.word "var",.word "date",.eq] ts)
  let ((x,named),t) ← Parser.names (← take [.semi] t)
  return ⟨b,← Parser.rows x named t.length t⟩

end JsProof.Test262.DateSetter
