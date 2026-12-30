import Test262IntlInvalidOptionsLex

/-!
The lexical binding, loop variable, shorthand property and message
interpolation must refer to the expected declarations. Unrolled
assertions are required to use the same service, key and locale.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInvalidOptions
open Values Objects


open Intl.Constraint (Column)
open Intl.Options (ascii)
open IntlReject.Read (introSite throws call endAssert endBody)
open PromiseMethod (take Reader)

namespace Read

def fields : List Column := [.calendar,.dateStyle,.timeStyle,.dayPeriod,.dateDigits,.zoneName,
  .dateNumbers,.durationNumbers,.relativeNumbers,.numbers,.durationDigits,.trailing,.roundingMode]

def column (s : Intl.Service) (key : String) : Option Column :=
  fields.find? fun c => decide (c.service = s ∧ c.name = key)

def signed (negative : Bool) : Reader Objects.Value
  | ⟨.word "#decimal",_⟩::⟨.number n,false⟩::⟨.number p,false⟩::t => do
    let value ← Decimal.ofParts negative n (-(Int.ofNat p))
    return (.primitive (.number value),t)
  | ⟨.number n,_⟩::t =>
    let x := Number.ofNat n
    some (.primitive (.number (if negative then x.negate else x)),t)
  | _ => none

def value : Reader Objects.Value
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | ⟨.word "null",_⟩::t => some (.primitive .null,t)
  | ⟨.word "true",_⟩::t => some (.primitive (.flag true),t)
  | ⟨.word "false",_⟩::t => some (.primitive (.flag false),t)
  | ⟨.minus,_⟩::t => signed true t
  | ts => signed false ts

def sequence : Nat → Reader (List Objects.Value)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← value ts
    if let some rest := take [.rb] t then return ([v],rest)
    let (vs,t) ← sequence n (← take [.comma] t)
    return (v::vs,t)

def locale : Reader Bool := fun ts => do
  if let some t := take [.str (ascii "en"),.comma,.lc] ts then return (false,t)
  return (true,← take [.lb,.rb,.comma,.lc] ts)

def assertion : Reader (Column × Bool) := fun ts => do
  let (s,t) ← call (← throws "RangeError" ts)
  guard (!s.supportedLocales)
  let (empty,t) ← locale t
  let ⟨.word key,_⟩::t := t | none
  return ((← column s.owner key,empty),t)

def declaration (arr : String) : Bool :=
  decide (arr = "invalidOptions" ∨ arr = "invalidCalendarOptions" ∨ arr = "invalidNumberingSystemOptions")

def loop (ts : Tokens) : Option Program := do
  let (check,t) ← introSite ts
  let ⟨.word name,_⟩::t ← take [.word "const"] t | none
  guard (declaration name)
  let (vs,t) ← sequence t.length (← take [.eq,.lb] t)
  let ⟨.word binder,_⟩::t ← take [.semi,.word "for",.lp,.word "const"] t | none
  let ((c,empty),t) ← assertion (← take [.word "of",.word name,.rp,.lc] t)
  guard (binder = c.name)
  guard (check = none ∨ check = some ⟨c.service,false⟩)
  let t ← endBody (← take [.rc] t)
  let [] ← take [.comma,.word "#substitution",.word binder,.rp,.semi,.rc] t | none
  return ⟨c,empty,true,vs⟩

def trial : Reader (Column × Bool × Objects.Value) := fun ts => do
  let ((c,empty),t) ← assertion ts
  let (v,t) ← value (← take [.colon] t)
  return ((c,empty,v),← endAssert (← endBody (← take [.rc] t)))

def series (c : Column) (empty : Bool) : Nat → Tokens → Option (List Objects.Value)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let ((d,next,x),t) ← trial ts
    guard (d = c ∧ next = empty)
    return x::(← series c empty n t)

def direct (ts : Tokens) : Option Program := do
  let ((c,empty,x),t) ← trial ts
  return ⟨c,empty,false,x::(← series c empty t.length t)⟩

end Read

def parse (ts : Tokens) : Option Program := Read.loop ts <|> Read.direct ts
end JsProof.Test262.IntlInvalidOptions
