import Test262IntlTemporalStyleLoops

/-!
The datetime program checks absent fields explicitly. Keep those
assertions in both the parser and the execution schedule.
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

def direct (value : Text) (flag : Bool) (note : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,.word "includes",
    .lp,.str value,.rp,.comma,.word (if flag then "true" else "false"),.comma,
    msg note,.rp,.semi]

def dateCalls (ts : Tokens) : Option Tokens := do
  let t ← byDay (fields false) ts
  let t ← take [.word "if",.lp,.word "dateStyle",.same,.str (ascii "full"),.rp,.lc] t
  take [.rc] (← direct weekdayHint.needle true (fragment false ++ ": day of week should appear") t)

def hidden (time : Bool) : List String → List Text → Tokens → Option Tokens
  | [],[],t => some t
  | k::ks,v::vs,t => do
    hidden time ks vs (← direct v false (fragment time ++ ": " ++ k ++ " should not appear") t)
  | _,_,_ => none

def datetime (ts : Tokens) : Option Tokens := do
  let t ← result .dateTime (← constructorCall true false (← loop false ts))
  let t ← hidden false (fields true) (timeNeedles .dateTime) (← dateCalls t)
  let t ← result .dateTime (← constructorCall false true (← loop true (← take [.rc] t)))
  let t ← hidden true (fields false) hiddenDates t
  let t ← byClock (fields true) (timeNeedles .dateTime) t
  let t ← loop true (← loop false (← take [.rc] t))
  let t ← result .dateTime (← constructorCall true true t)
  take [.rc,.rc] (← byClock (fields true) (timeNeedles .dateTime) (← dateCalls t))

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← declarations ts
  let t ← helpers p.shape t
  let [] ← if p.shape = .dateTime then datetime t else simple p.shape t | none
  return p

end JsProof.Test262.IntlTemporalStyle
