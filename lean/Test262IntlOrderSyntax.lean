import ObjectIntlOrderProof
import Test262IntlConstructionSyntax

/-!
The direct property reader tracks actual push arguments and returned
strings independently of the expected array. All plain template messages
are effect free. A substitution, escape or line terminator is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOrder
open Objects
open Values (Text)


open Objects.Intl.Options.Order (Body Trial Property)
open Objects.Intl (Service)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

structure Program where
  service : Service
  trials : List Trial
  deriving Repr, Lean.ToExpr

private def message : List Char → Option (List Char)
  | [] => none
  | '`'::t => some t
  | c::t => if c = '$' || c = '\\' || c.toNat < 32 || 126 < c.toNat then none else message t

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    return ⟨.word "#message",line⟩::(← scan n false (← message cs))
  | n+1,line,c::cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan n part.after tail)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 65536 then reject "syntax" "large Intl order script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported Intl option order token"
  | some ts => .ok ts

namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (service ascii)

def labels : Reader (List Text)
  | ⟨.rb,_⟩::t => some ([],t)
  | ⟨.str name,_⟩::⟨.rb,_⟩::t => some ([name],t)
  | ⟨.str name,_⟩::⟨.comma,_⟩::t => do
    let (names,t) ← labels t
    return (name::names,t)
  | _ => none

def compare (name : String) (ts : Tokens) : Option (List Text × Tokens) := do
  let (expected,t) ← labels (← take [.word "assert",.dot,.word "compareArray",.lp,.word name,
    .comma,.lb] ts)
  return (expected,← take [.rp,.semi] t)

def push (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str label,_⟩::t ← take [.word name,.dot,.word "push",.lp] ts | none
  return (label,← take [.rp,.semi] t)

def field (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.word name,_⟩::t ← take [.word "get"] ts | none
  return (name,← take [.lp,.rp,.lc] t)

def direct (ts : Tokens) : Option (Property × Tokens) := do
  let (name,t) ← field ts
  let (label,t) ← push "callOrder" t
  let ⟨.lc,false⟩::t ← take [.word "return"] t | none
  let (converted,t) ← push "callOrder" (← take [.word "toString",.lp,.rp,.lc] t)
  let ⟨.str result,false⟩::t ← take [.word "return"] t | none
  let t ← take [.semi,.rc,.rc,.semi,.rc] t
  return (⟨name,.supply label converted result⟩,t)

def properties (single : Reader Property) : Nat → Reader (List Property)
  | _,⟨.rc,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (p,t) ← single ts
    if let ⟨.rc,_⟩::t := t then return ([p],t)
    let (tail,t) ← properties single n (← take [.comma] t)
    return (p::tail,t)

def directProgram (ts : Tokens) : Option Program := do
  let (s,t) ← service (← take [.word "const",.word "callOrder",.eq,.lb,.rb,.semi,.word "new"] ts)
  let (ps,t) ← properties direct ts.length (← take [.lp,.lb,.rb,.comma,.lc] t)
  let (expected,[]) ← compare "callOrder" (← take [.rp,.semi] t) | none
  return ⟨s,[⟨ps,false,expected⟩]⟩
end Read
end JsProof.Test262.IntlOrder
