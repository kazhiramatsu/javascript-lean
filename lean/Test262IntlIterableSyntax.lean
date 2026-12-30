import Test262PromiseMethodLex

/-!
ListFormat callbacks include a postfix update, a loose numeric guard
and a return that discards a primitive. Tokenize == as a single token.
Keep line terminators on restricted productions and before ASI.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev Reader := PromiseMethod.Reader

inductive Method where
  | format
  | parts
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .format => "format"
  | .parts => "formatToParts"

inductive Action where
  | invalid (value : Nat)
  | throwNext
  | throwValue
  deriving Repr, Lean.ToExpr, DecidableEq

structure Next where
  closeAt : Option Nat
  trigger : Option (Nat × Action)
  limit : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | acquireFailure
  | series (next : Next)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Expected where
  | success | custom | type
  deriving Repr, Lean.ToExpr, DecidableEq

structure Checks where
  exit : Expected
  count : Option Nat
  closed : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | empty (method : Method)
  | observe (method : Method) (body : Body) (checks : Checks)
  deriving Repr, Lean.ToExpr

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'<'::t => do return ⟨.word "#lt",line⟩::(← scan n false t)
  | _+1,_,'='::'='::'='::_ => none
  | n+1,line,'='::'='::t => do return ⟨.word "#eq",line⟩::(← scan n false t)
  | n+1,line,c::t => do
    let (part,rest) ← PromiseMethod.extra line c t
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large ListFormat example"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported ListFormat token"

namespace Read

def natural : Reader Nat
  | ⟨.number n,_⟩::t => do guard (n ≤ 8); return (n,t)
  | _ => none

def method : Reader Method
  | ⟨.word "format",_⟩::t => some (.format,t)
  | ⟨.word "formatToParts",_⟩::t => some (.parts,t)
  | _ => none

def access : List Lexeme := [.word "this",.dot,.word "count"]

def raises (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  guard (sameLine t)
  take [.word "new",.word "CustomError",.lp,.rp] t

def returns (ts : Tokens) : Option Tokens := do
  let t ← take [.word "return"] ts
  guard (sameLine t)
  return t

def trigger : Reader (Option (Nat × Action)) := fun ts => do
  let head := [.word "if",.lp] ++ access
  if let some t := take (head ++ [.word "#eq"]) ts then
    let (n,t) ← natural t
    let t ← take [.rp,.lc] t
    if let some t := raises t then
      return (some (n,.throwNext),← take [.semi,.rc] t)
    let t ← take [.lc,.word "done",.colon,.word "false",.comma] (← returns t)
    if let some t := take [.word "value",.colon] t then
      let (v,t) ← natural t
      return (some (n,.invalid v),← take [.rc,.semi,.rc] t)
    let t ← take [.word "get",.word "value",.lp,.rp,.lc] t
    return (some (n,.throwValue),← take [.rc,.rc,.semi,.rc] (← raises t))
  return (none,ts)

end Read
end JsProof.Test262.IntlIterable
