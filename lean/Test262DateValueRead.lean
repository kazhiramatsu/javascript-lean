import Test262DateCaptureWrite

/-!
Parse the observable callback and each subsequent conversion. A
reference Date is constructed only after the setter returns. Preserve
the distinction between omitted and explicit undefined arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValue
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (take word Tokens Reader string endTest)
open DateExpr.Parser (signed)
open DateSetter (Birth Expected)
open DateSetter.Parser (birth)

structure Callback where
  answer : Int
  method : Method
  leading : List Epoch
  count : Nat
  length : Nat
  expected : Expected
  deriving Lean.ToExpr

structure Row where
  method : Method
  args : List Scalar
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  start : Birth
  first : Callback
  rest : List Row
  deriving Lean.ToExpr

namespace Parser

def hook (ts : Tokens) : Option (Int × Tokens) := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,
    .word "var",.word "arg",.eq,.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,
    .word "args",.eq,.word "arguments",.semi,.word "thisValue",.eq,.word "this",.semi,
    .word "callCount",.addEq,.number 1,.semi,.word "return"] ts
  let ⟨_,false⟩::_ := t | none
  let (n,t) ← signed t
  return (n,← take [.semi,.rc,.rc,.semi,.word "var",.word "args",.comma,.word "thisValue",
    .comma,.word "returnValue",.semi] t)

def leading : Nat → Reader (List Epoch)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.word "arg",.rp,.semi] ts then return ([],t)
    let (n,t) ← signed ts
    let (xs,t) ← leading fuel (← take [.comma] t)
    return (.finite n::xs,t)

def call (ts : Tokens) : Option (Method × Tokens) := do
  let (name,t) ← word (← take [.word "returnValue",.eq,.word "date",.dot] ts)
  return (← Method.read name,← take [.lp] t)

def claim (slot : List Runtime.Lexeme) :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ slot ++ [.comma])

def expected (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← claim [.word "returnValue"] ts
  if let some (b,t) := birth t then
    return (.instance b,← endTest (← take [.dot,.word "getTime",.lp,.rp] t))
  let (.numeric e,t) ← DateGetter.Parser.expected false t | none
  return (.literals e e,← endTest t)

def first (ts : Tokens) : Option (Callback × Tokens) := do
  let (n,t) ← hook ts
  let (m,t) ← call t
  let (xs,t) ← leading 4 t
  let ⟨.js (.number k),_⟩::t ← claim [.word "callCount"] t | none
  let ⟨.js (.number len),_⟩::t ← claim [.word "args",.dot,.word "length"] (← endTest t) | none
  let t ← claim [.word "thisValue"] (← endTest t)
  let (goal,t) ← expected (← endTest (← take [.word "arg"] t))
  return (⟨n,m,xs,k,len,goal⟩,t)

def arg : Reader Scalar
  | ⟨.js (.word "undefined"),_⟩::t => some (.missing,t)
  | ⟨.js (.word "null"),_⟩::t => some (.nullish,t)
  | ⟨.js (.word "true"),_⟩::t => some (.boolean true,t)
  | ⟨.js (.word "false"),_⟩::t => some (.boolean false,t)
  | ⟨.js (.str s),_⟩::t => some (.text s,t)
  | t => do
    let (n,t) ← signed t
    return (.number n,t)

def args : Nat → Reader (List Scalar)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.rp,.semi] ts then return ([],t)
    let (x,t) ← arg ts
    if let some t := take [.rp,.semi] t then return ([x],t)
    let (xs,t) ← args fuel (← take [.comma] t)
    return (x::xs,t)

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (m,t) ← call t
    let (xs,t) ← args 4 t
    let (goal,t) ← expected t
    return ⟨m,xs,goal⟩::(← rows fuel t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← birth (← take [.word "var",.word "date",.eq] ts)
  let (q,t) ← Parser.first (← take [.semi] t)
  return ⟨b,q,← Parser.rows t.length t⟩

end JsProof.Test262.DateValue
