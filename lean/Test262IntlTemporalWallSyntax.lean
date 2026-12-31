import ObjectIntlTemporalWallOrder
import ObjectIntlTemporalWallFind
import Test262IntlTemporalEraInput
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Strings, from calls and formatter options come first. The optional helper
destructures source only on interval records. Require the two restricted
line boundaries, immediately after return and immediately before =>.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWall
open Values (Text Number)
open Objects


open Intl.TemporalWall
open Intl.Options (ascii)
open IntlTemporalEra (Form)
open IntlDateFraction (take Reader arrow immediate)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens

def next : IntlLocaleCut.Step := fun line ch cs =>
  match ch,cs with
  | '|','|'::rest => some (.symbol (.word "||"),rest)
  | c,t => Runtime.Lex.read false line c t

def lexAll := IntlLocaleCut.lexAll next

def id (s : Shape) (c : City) := s.id ++ "_" ++ c.id
def dtf (c : City) := "dtf_" ++ c.id
def raw (c : City) := "datetime_" ++ c.id

def introString (c : City) := take [.word "const",.word (raw c),.eq,.str c.source,.semi]

def introTemporal (s : Shape) (c : City) := take [.word "const",.word (id s c),.eq,
  .word "Temporal",.dot,.word s.family.name,.dot,.word "from",.lp,.word (raw c),.rp,.semi]

def introFormatter (c : City) := take [.word "const",.word (dtf c),.eq,.word "new",.word "Intl",
  .dot,.word "DateTimeFormat",.lp,.str (ascii "en-US"),.comma,.lc,.word "dateStyle",.colon,
  .str (ascii "short"),.comma,.word "timeStyle",.colon,.str (ascii "short"),.comma,
  .word "timeZone",.colon,.str (ascii c.zone),.rc,.rp,.semi]

def many : List (Shape × City) → Tokens → Option Tokens
  | [],ts => some ts
  | (s,c)::more,ts => do many more (← introTemporal s c ts)

def initial (ts : Tokens) : Option Tokens := do
  let t ← introString .la (← introString .apia ts)
  introFormatter .la (← introFormatter .apia (← many inputs t))

def helper (pair : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "find_part",.lp,.word "parts",.comma,
    .word "expected_type"] ts
  let t ← if pair then take [.comma,.word "expected_source"] t else some t
  let t ← take [.rp,.lc,.word "return"] t
  let t ← immediate [.word "parts",.dot,.word "find",.lp,.lp,.lc,.word "type"] t
  let t ← if pair then take [.comma,.word "source"] t else some t
  let t ← arrow (← take [.rc,.rp] t)
  let t ← take [.word "type",.same,.word "expected_type"] t
  let t ← if pair then take [.both,.lp,.word "source",.same,.word "expected_source",.word "||",
    .word "source",.same,.str (ascii "shared"),.rp] t else some t
  take [.rp,.dot,.word "value",.semi,.rc] t

def call (m : Form) (s : Site) (ts : Tokens) : Option Tokens := do
  let t ← take [.word (dtf s.city),.dot,.word m.method,.lp] ts
  if m.range then take [.word (id s.kind .apia),.comma,.word (id s.kind .la),.rp] t
  else take [.word (id s.kind s.city),.rp] t

end JsProof.Test262.IntlTemporalWall
