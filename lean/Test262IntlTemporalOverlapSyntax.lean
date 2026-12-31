import Test262IntlTemporalOverlapBind
import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax

/-!
The numeric-separator BigInt token is accepted only as one complete
spelling with an otherwise unavailable token identity. All other leaves
use the common restricted decimal Script lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalOverlap
open Values (Text Number)
open Objects


open Intl.TemporalOverlap
open IntlTemporalEra (Form)
open Intl.Options (ascii)

open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def million := "#1_000_000n"

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '1' then
    match IntlDateFraction.consume (bytes "_000_000n") cs with
    | some (';'::t) => some (.symbol (.word million),';'::t)
    | _ => Runtime.Lex.read false line c cs
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def name : Subject → String
  | .instant => "instant"
  | .plain .dateTime => "plainDateTime"
  | .plain .date => "plainDate"
  | .plain .monthDay => "plainMonthDay"
  | .plain .yearMonth => "plainYearMonth"
  | .plain .time => "plainTime"

def readArgs : List TemporalConstruct.Literal → Tokens → Option Tokens
  | [],ts => take [.rp,.semi] ts
  | .integer (.ofNat n)::xs,ts => do
    let ts ← take [.number n] ts
    readArgs xs (← if xs.isEmpty then some ts else take [.comma] ts)
  | [.big z],ts => if z = total then take [.word "sampleEpochNs",.rp,.semi] ts else none
  | _,_ => none

def constructors : List Subject → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,ts => do
    let ts ← take [.word "const",.word (name k),.eq,.word "new",.word "Temporal",.dot,
      .word k.family.name,.lp] ts
    constructors ks (← readArgs (input k).args ts)

def bindings (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "const",.word "sampleEpochMs",.eq,.number millis.natAbs,.semi,
    .word "const",.word "sampleEpochNs",.eq,.word "BigInt",.lp,.word "sampleEpochMs",
    .rp,.star,.word million,.semi,.word "const",.word "legacyDate",.eq,.word "new",
    .word "Date",.lp,.word "sampleEpochMs",.rp,.semi] ts
  constructors arguments ts

def options : List (String × String) → Tokens → Option Tokens
  | [],ts => take [.rc,.rp,.semi] ts
  | (k,v)::xs,ts => do
    let t ← take [.word k,.colon,.str (ascii v)] ts
    options xs (← if xs.isEmpty then some t else take [.comma] t)

def formatter (s : Setting) := s.id ++ "Formatter"

def construct (s : Setting) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word (formatter s),.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.word "undefined",.comma,.lc] ts
  options s.options t

def ref : Reference → String
  | .date s => s.id ++ "Result"
  | .wallTime => "timeStylePlainDateTimeResult"

def invoke (m : Form) (s : Setting) (key : String) (encoded : Bool)
    (ts : Tokens) : Option Tokens := do
  let ts ← if m.parts && encoded then
    take [.word "JSON",.dot,.word "stringify",.lp] ts else some ts
  let ts ← take [.word (formatter s),.dot,.word m.method,.lp,.word key] ts
  let ts ← if m.range then take [.comma,.word key] ts else some ts
  take (if m.parts && encoded then [.rp,.rp] else [.rp]) ts

def save (m : Form) (s : Setting) (key : String) (r : Reference)
    (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word (ref r),.eq] ts
  take [.semi] (← invoke m s key true t)

def setup (m : Form) (s : Setting) (ts : Tokens) : Option Tokens := do
  save m s "legacyDate" (.date s) (← construct s ts)

def mode (ts : Tokens) : Option Form := do
  let ts ← take [.word "const",.word (ref (.date .short)),.eq] (← construct .short ts)
  let (parts,t) := match ts with
    | ⟨.word "JSON",_⟩::_ => (true,ts)
    | _ => (false,ts)
  let t ← if parts then take [.word "JSON",.dot,.word "stringify",.lp] t else some t
  let ⟨.word method,_⟩::_ ← take [.word (formatter .short),.dot] t | none
  let m : Form := ⟨method == "formatRange" || method == "formatRangeToParts",parts⟩
  guard (method = m.method)
  return m

end JsProof.Test262.IntlTemporalOverlap
