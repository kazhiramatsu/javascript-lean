import Test262DateWhole
import Test262DateBirth

/-!
The first receiver is checked for a finite time. Every subsequent
trial explicitly resets it. Only the return value is asserted after the
write. The proof will also establish the new value of the internal slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateClip
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (Tokens Reader take endTest word)
open DateExpr.Parser (expr)

structure Row where
  start : DateExpr.Expr
  method : Method
  args : List DateExpr.Expr
  deriving Lean.ToExpr

structure Program where
  decls : List DateExpr.Decl
  first : Row
  rest : List Row
  deriving Lean.ToExpr

namespace Parser

def vars : Nat → Reader (List DateExpr.Decl)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (name,t) ← word (← take [.word "var"] ts)
    let t ← take [.eq] t
    if name == "date" then return ([],t)
    guard (name != "returnValue")
    let (v,t) ← expr t
    let (ds,t) ← vars fuel (← take [.semi] t)
    return ((name,v)::ds,t)

def args : Nat → Reader (List DateExpr.Expr)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (x,t) ← expr ts
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← args fuel (← take [.comma] t)
    return (x::xs,t)

def row (first : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let t ← if first then some ts else take [.word "date",.eq] ts
  let (start,t) ← expr (← take [.word "new",.word "Date",.lp] t)
  let t ← take [.rp,.semi] t
  let t ← if first then do
      let t ← take [.word "var",.word "returnValue",.semi,.word "assert",.dot,
        .word "notSameValue",.lp,.word "date",.dot,.word "getTime",.lp,.rp,.comma,.word "NaN"] t
      endTest t
    else some t
  let (s,t) ← word (← take [.word "returnValue",.eq,.word "date",.dot] t)
  let m ← Method.read s
  let (values,t) ← args 4 (← take [.lp] t)
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "returnValue",
    .comma,.word "NaN"] t
  return (⟨start,m,values⟩,← endTest t)

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (q,t) ← row false t
    return q::(← rows fuel t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (ds,t) ← Parser.vars ts.length ts
  let (q,t) ← Parser.row true t
  return ⟨ds,q,← Parser.rows t.length t⟩

end JsProof.Test262.DateClip
