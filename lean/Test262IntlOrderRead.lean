import Test262IntlOrderSyntax

/-!
The four getter objects use distinct lexical log arrays. A catch
assertion must refer to the matching object and compare its own log.
The first object has no log declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOrder
open Values Objects


open Objects.Intl.Options.Order (Trial)
namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (service ascii)

def failing (logger : Option String) (ts : Tokens) :
    Option (Intl.Options.Order.Property × Tokens) := do
  let (name,t) ← field ts
  match t with
  | ⟨.word "throw",_⟩::⟨.str message,false⟩::r =>
    return (⟨name,.poison message⟩,← take [.semi,.rc] r)
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::r =>
    return (⟨name,.custom⟩,← take [.word "CustomError",.lp,.rp,.semi,.rc] r)
  | _ =>
    let log ← logger
    let (label,r) ← push log t
    return (⟨name,.record label⟩,← take [.rc] r)

def declared (name : String) (capture : Bool) (ts : Tokens) :
    Option (List Intl.Options.Order.Property × Tokens) := do
  let log := name ++ "captures"
  let t ← if capture then take [.word "const",.word log,.eq,.lb,.rb,.semi] ts else some ts
  let (members,t) ← properties (failing (if capture then some log else none)) ts.length
    (← take [.word "const",.word name,.eq,.lc] t)
  return (members,← take [.semi] t)

def attempt (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "CustomError",
    .comma,.lp,.rp] ts | none
  take [.lc,.word "new",.word "Intl",.dot,.word "RelativeTimeFormat",.lp,.str (ascii "en"),
    .comma,.word name,.rp,.semi,.rc,.comma,.word "#message",.rp,.semi] t

def observes (name : String) (members : List Intl.Options.Order.Property)
    (ts : Tokens) : Option (Trial × Tokens) := do
  let (expected,tail) ← compare (name ++ "captures") (← attempt name ts)
  return (⟨members,true,expected⟩,tail)

def abrupt (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "CustomError",.lp,.rp,.lc,.rc] ts
  let (a,t) ← declared "o1" false t
  let (b,t) ← declared "o2" true t
  let (c,t) ← declared "o3" true t
  let (d,t) ← declared "o4" true t
  let t ← attempt "o1" t
  let (b,t) ← observes "o2" b t
  let (c,t) ← observes "o3" c t
  let (d,[]) ← observes "o4" d t | none
  return ⟨.relative,[⟨a,true,[]⟩,b,c,d]⟩
end Read

def parse (ts : Tokens) := Read.directProgram ts <|> Read.abrupt ts
end JsProof.Test262.IntlOrder
