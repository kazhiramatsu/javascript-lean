import ObjectIntlOrderLog
import Test262IntlOrderSyntax

/-!
The helper name, label, actual and expected log bindings, receiver,
locale, options argument and final comparison are read separately.
Fields are restricted to primitive data. No computed names or shorthand
can cause evaluation during literal creation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOrderObserver
open Values Objects


open Intl.Options.Observer (Entry Bag)
open Objects.Intl (Service)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

structure Program where
  service : Service
  bag : Bag
  expected : List Text
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message)
open IntlConstruction.Read (service ascii)
open IntlOrder.Read (labels)

def entry : Tokens → Option (Entry × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.absent,t)
  | ⟨.word "true",_⟩::t => some (.yes,t)
  | ⟨.number 3,_⟩::t => some (.three,t)
  | ⟨.str value,_⟩::t => some (.text value,t)
  | _ => none

def bag : Nat → Tokens → Option (Bag × Tokens)
  | _,⟨.rc,_⟩::t => some ([],t)
  | n+1,⟨.word name,_⟩::⟨.colon,_⟩::t => do
    guard (name != "__proto__")
    let (value,t) ← entry t
    let ⟨.comma,_⟩::t := t | none
    let (tail,t) ← bag n t
    guard (!(tail.any fun p => decide (p.1 = name)))
    return ((name,value)::tail,t)
  | _,_ => none

def actual (kind name : String) :=
  take [.word kind,.word name,.eq,.lb,.rb,.semi]

def array (kind name : String) (ts : Tokens) : Option (List Text × Tokens) := do
  let (items,t) ← labels (← take [.word kind,.word name,.eq,.lb] ts)
  return (items,← take [.semi] t)

def helper (kind record : String) (ts : Tokens) : Option (Bag × Tokens) := do
  let (members,t) ← bag ts.length (← take [.word kind,.word "options",.eq,
    .word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,.word record,.comma,.lc] ts)
  return (members,← take [.comma,.str (ascii "options"),.rp,.semi] t)

def finish (expected record : String) (s : Service) (ts : Tokens) : Option Unit := do
  let (owner,t) ← service (← take [.word "new"] ts)
  guard (s = owner)
  let locale := if s = .dateTime then JsProof.Test262.Runtime.Lexeme.str (ascii "en") else .word "undefined"
  let [] ← message (← take [.lp,locale,.comma,.word "options",.rp,.semi,.word "assert",
    .dot,.word "compareArray",.lp,.word record,.comma,.word expected] t) | none
  return ()

def general (ts : Tokens) : Option Program := do
  let (items,t) ← array "let" "optionKeys" ts
  let ⟨.word kind,_⟩::_ := t | none
  guard (kind = "let" ∨ kind = "const")
  let (members,t) ← helper kind "reads" (← actual kind "reads" t)
  let owner ← (do finish "optionKeys" "reads" .number t; pure Service.number) <|>
    (do finish "optionKeys" "reads" .plural t; pure Service.plural)
  return ⟨owner,members,items⟩

def duration (ts : Tokens) : Option Program := do
  let (items,t) ← array "const" "expected" (← actual "var" "actual" ts)
  let (members,t) ← helper "const" "actual" t
  finish "expected" "actual" .duration (← take [.word "let",.word "nf",.eq] t)
  return ⟨.duration,members,items⟩

def date (ts : Tokens) : Option Program := do
  let (items,t) ← array "const" "expected" ts
  let (members,t) ← helper "const" "actual" (← actual "const" "actual" t)
  finish "expected" "actual" .dateTime t
  return ⟨.dateTime,members,items⟩
end Read

def parse (ts : Tokens) := Read.general ts <|> Read.duration ts <|> Read.date ts
end JsProof.Test262.IntlOrderObserver
