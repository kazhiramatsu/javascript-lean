import ObjectIntlDateStyleColumn
import Test262IntlExponentLex
import Test262NumericText

/-!
The source table states both inputs and expected resolved values. Read the complete loop and projection tests, including statement boundaries in user-written conversion methods. A separate sequence checks timeZoneName directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateStyle
open Values Objects


open Intl.DateStyle
open Intl.DateConflict (Input)
open Intl.Options (ascii)
open IntlNumeral.Read (Words text rows)
open PromiseMethod (Reader take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlExponent.lexAll

structure Program where
  key : Field
  items : List Row
  deriving Repr, Lean.ToExpr

namespace Read
def q (s : String) := Runtime.Lexeme.str (ascii s)
def primitive : Reader Source
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.number n,_⟩::t => if n ≤ 3 then some (.number (.ofNat n),t) else none
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word token,_⟩::t => do
    let spelling ← ["2.9","1.00001"].find? (fun s => decide (token = "#decimal:" ++ s))
    return (.number (← NumericText.toNumber (ascii spelling)),t)
  | _ => none

def custom : Reader Source := fun ts => do
  let ⟨.lc,_⟩::⟨.word name,_⟩::t := ts | none
  let ⟨.str raw,false⟩::t ← take [.lp,.rp,.lc,.word "return"] t | none
  let t ← take [.semi,.rc] t
  if name = "valueOf" then
    return (.fallback raw,← take [.comma,.word "toString",.colon,.word "undefined",.rc] t)
  guard (name = "toString")
  return (.method raw,← take [.rc] t)

def expected : Reader (Option Input)
  | ⟨.word "undefined",_⟩::t => some (none,t)
  | ⟨.number n,_⟩::t => if n ≤ 3 then some (some (.number n),t) else none
  | ⟨.str s,_⟩::t => some (some (.string s),t)
  | _ => none

def row : Reader Row := fun ts => do
  let t ← take [.lb] ts
  let (x,t) ← primitive t <|> custom t
  let (e,t) ← expected (← take [.comma] t)
  return (⟨x,e⟩,← take [.rb] t)

def construct : Words :=
  [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,q "en",.comma,.lc]
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def resolve : Words := [.word "dtf",.dot,.word "resolvedOptions",.lp,.rp]

def body (field : Field) : Words :=
  [.comma,.word "expected",.rb,.word "of",.word "validOptions",.rp,.lc,.word "const",.word "dtf",.eq] ++
  construct ++ [.word field.key,.rc,.rp,.semi,.word "const",.word "options",.eq] ++ resolve ++ [.semi] ++
  same ++ [.word "options",.dot,.word field.key,.comma,.word "expected",.rp,.semi,.word "const",
    .word "propdesc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "options",
    .comma,q field.key,.rp,.semi,.word "if",.lp,.word "expected",.same,.word "undefined",.rp,.lc] ++
  same ++ [.word "propdesc",.comma,.word "undefined",.rp,.semi,.rc,.word "else",.lc] ++
  same ++ [.word "propdesc",.dot,.word "value",.comma,.word "expected",.rp,.semi,.rc,.rc]

def loop (ts : Tokens) : Option Program := do
  let (xs,t) ← rows row 36 (← take [.word "const",.word "validOptions",.eq,.lb] ts)
  let ⟨.word key,_⟩::t ← take [.semi,.word "for",.lp,.word "const",.lb] t | none
  let f ← [Field.date,.time,.period,.digits].find? (fun f => decide (f.key = key))
  let [] ← take (body f) t | none
  return ⟨f,xs⟩

def zone : Reader Row := fun ts => do
  let t ← take ([.word "dtf",.eq] ++ construct ++ [.word "timeZoneName",.colon]) ts
  let (x,t) ← text t
  let t ← take ([.rc,.rp,.semi] ++ same ++ resolve ++ [.dot,.word "timeZoneName",.comma]) t
  let (v,t) ← text t
  return (⟨.text x,some (.string v)⟩,← take [.rp,.semi] t)

def zones : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← zone t
    return x :: (← zones n t)
end Read

def parse (ts : Tokens) : Option Program :=
  Read.loop ts <|> (do
    let xs ← Read.zones 24 (← take [.word "var",.word "dtf",.semi] ts)
    return ⟨.zone,xs⟩)
end JsProof.Test262.IntlDateStyle
