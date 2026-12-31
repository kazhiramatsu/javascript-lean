import Test262IntlTemporalStyleTable

/-!
Date and time subsets have opposite incompatible-style loops. Inner
formatters use their own block-scoped dtf. The comparison reads the
result bound in the immediately enclosing loop. Argument order and
the restricted arrow boundary in assert.throws are checked exactly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalStyle
open Values (Text Number)
open Objects


open Intl.TemporalStyle
open Intl.DatePlain (Shape)
open Intl.Options (ascii)

open IntlDateFraction (take arrow)
open JsProof.Test262.Runtime (Lexeme)

def loop (time : Bool) := take [.word "for",.lp,.word "let",.word (key time),.word "of",
  .word (key time ++ "s"),.rp,.lc]

def constructorCall (date time : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word "dtf",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.word "locale",.comma,.lc] ts
  let t ← if date then take [.word "dateStyle",.comma] t else some t
  let t ← if time then take [.word "timeStyle",.comma] t else some t
  take [.word "timeZone",.rc,.rp,.semi] t

def invoke (s : Shape) := take [.word "dtf",.dot,.word "format",.lp,.word (label s),.rp]

def result (s : Shape) (ts : Tokens) : Option Tokens := do
  take [.semi] (← invoke s (← take [.word "let",.word "result",.eq] ts))

def errorCase (s : Shape) (time : Bool) (ts : Tokens) : Option Tokens := do
  let t ← constructorCall (!time) time (← loop time ts)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  take [.comma,msg (fragment time),.rp,.semi,.rc] (← invoke s (← arrow t))

def nested (s : Shape) (time : Bool) (ts : Tokens) : Option Tokens := do
  let t ← constructorCall true true (← loop (!time) ts)
  let t ← invoke s (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  take [.comma,.word "result",.comma,msg "dateStyle = ${dateStyle}, timeStyle = ${timeStyle}",
    .rp,.semi,.rc,.rc] t

def byDay : List String → Tokens → Option Tokens
  | [],t => some t
  | k::ks,t => do
    byDay ks (← take [.word "ensureDateField",.lp,.word "result",.comma,.str (ascii k),.comma,
      .word "dateStyle",.rp,.semi] t)

def byClock : List String → List Text → Tokens → Option Tokens
  | [],[],t => some t
  | k::ks,v::vs,t => do
    byClock ks vs (← take [.word "ensureTimeField",.lp,.word "result",.comma,.str (ascii k),
      .comma,.str v,.comma,.word "timeStyle",.rp,.semi] t)
  | _,_,_ => none

def simple (s : Shape) (ts : Tokens) : Option Tokens := do
  let time := decide (s = .time)
  let t ← errorCase s (!time) ts
  let t ← result s (← constructorCall (!time) time (← loop time t))
  let t ← if time then byClock (fields true) (timeNeedles s) t else byDay (fields false) t
  nested s time t

end JsProof.Test262.IntlTemporalStyle
