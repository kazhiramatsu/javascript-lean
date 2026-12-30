import Test262IntlUnboundMethodsExtract
import Test262IntlUnboundMethodsDate
import Test262PromiseMethodLex

/-!
The receiver alias and the extracted method have distinct lexical
bindings. A call on the former and an identifier call on the latter
cannot be interchanged. Check the arrow line restriction and retain
every call argument and every explicit receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnboundMethods
open Values Objects


open GeneratorMeta (ascii)
open IntlReceiverCalls (Target)
open PromiseMethod (Reader take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Program where
  | unbound (f : API) (args : Args)
  | dates (a : Range) (xs : List Target)
  deriving Repr, Lean.ToExpr

namespace Read
def variableName (a : API) := match a.service with
  | .duration => "df"
  | .number => "nf"
  | _ => "pr"

def arguments : Reader Args
  | ⟨.rp,_⟩::t => some (.none,t)
  | ⟨.number x,_⟩::⟨.comma,_⟩::⟨.number y,_⟩::⟨.rp,_⟩::t => some (.pair x y,t)
  | ts => do
    let ⟨.number h,_⟩::t ← take [.lc,.word "hours",.colon] ts | none
    let ⟨.number m,_⟩::t ← take [.comma,.word "minutes",.colon] t | none
    let ⟨.number s,_⟩::t ← take [.comma,.word "seconds",.colon] t | none
    return (.duration h m s,← take [.rc,.rp] t)

def extracted (ts : Tokens) : Option Program := do
  let ⟨.word varName,_⟩::t ← take [.word "const"] ts | none
  let ⟨.word service,_⟩::t ← take [.eq,.word "new",.word "Intl",.dot] t | none
  let ⟨.word member,_⟩::t ← take [.lp,.rp,.semi,.word "let"] t | none
  let ⟨.str prop,_⟩::t ← take [.eq,.word varName,.lb] t | none
  let apis : List API := [.duration,.durationParts,.durationResults,.range,.rangeParts,.plural]
  let f ← apis.find? fun item => decide (service = item.service.name ∧ prop = ascii item.name)
  guard (variableName f = varName ∧ member = if f = .plural then "sr" else "f")
  let t ← take [.rb,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word member,.comma,.str (ascii "function"),.rp,.semi] t
  let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] t | none
  let (xs,t) ← arguments (← take [.lc,.word member,.lp] t)
  let t := (take [.semi] t).getD t
  let [] ← take [.rc,.rp,.semi] t | none
  return .unbound f xs

def target : Reader Target := fun ts => do
  if let some t := take [.lc,.rc] ts then return (.literal,t)
  if let some t := take [.word "new",.word "Date",.lp,.rp] ts then return (.clock,t)
  let t ← take [.word "Intl",.dot,.word "DateTimeFormat"] ts
  if let some rest := take [.dot,.word "prototype"] t then return (.proto,rest)
  return (.ctor,t)

def series (a : Range) : Nat → Tokens → Option (List Target)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc,.word a.api.name,.dot,.word "call",.lp] ts
    let (x,t) ← target t
    let ⟨.str _,_⟩::t ← take [.rp,.semi,.rc,.comma] t | none
    let xs ← series a n (← take [.rp,.semi] t)
    guard (xs.any (fun y => decide (x = y)) = false)
    return x::xs

def dates (a : Range) (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word a.api.name,.eq,.word "Intl",.dot,.word "DateTimeFormat",
    .dot,.word "prototype",.dot,.word a.api.name,.semi] ts
  return .dates a (← series a t.length t)
end Read

def parse (ts : Tokens) :=
  Read.extracted ts <|> Read.dates .dates ts <|> Read.dates .parts ts

def verify : Program → Bool
  | .unbound a _ => a.site.admitted
  | .dates a xs => checked a xs

def Passed : Program → Prop
  | .unbound a args => Extracted a args
  | .dates a xs => Borrowed a xs

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | unbound a xs => exact extracted ok xs
  | dates a xs => exact borrowed ok
end JsProof.Test262.IntlUnboundMethods
