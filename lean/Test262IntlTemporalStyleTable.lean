import Test262IntlTemporalStyleTokens
import ObjectIntlTemporalStyleHint

/-!
Read the complete expectation objects including all trailing commas,
field names and primitive values. Reject duplicate or omitted entries.
The concrete expectations are kept for the proof, not used as output data.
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

structure Program where
  shape : Shape
  dates : List (List Hint)
  times : List (List Bool)
  deriving Repr, Lean.ToExpr

def verify (p : Program) :=
  decide (p.dates = table p.shape ∧ p.times = flags p.shape)

def keyName (s : Shape) (time : Bool) :=
  if s = .dateTime then (if time then "expectedTime" else "expectedDate") else "expected"

def bool : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def hint (ts : Tokens) : Option (Hint × Tokens) := do
  let ⟨.lb,_⟩::⟨.str needle,_⟩::⟨.comma,_⟩::t := ts | none
  let (flag,t) ← bool t
  return (⟨needle,flag⟩,← take [.rb] t)

def entries (read : Reader α) : List String → Reader (List α)
  | [],ts => some ([],ts)
  | name::xs,t => do
    let (a,t) ← read (← take [.word name,.colon] t)
    let (b,t) ← entries read xs (← take [.comma] t)
    return (a::b,t)

def sub (read : Reader α) (time : Bool) (ts : Tokens) : Option (List α × Tokens) := do
  let (xs,t) ← entries read (fields time) (← take [.lc] ts)
  return (xs,← take [.rc] t)

def collect (read : Reader α) (s : Shape) (time : Bool)
    (ts : Tokens) : Option (List (List α) × Tokens) := do
  let t ← take [.word "const",.word (keyName s time),.eq,.lc] ts
  let (rows,t) ← entries (sub read time) (styles.map Style.name) t
  return (rows,← take [.rc,.semi] t)

def declarations (ts : Tokens) : Option (Program × Tokens) := do
  let (s,t) ← start ts
  let (d,t) ← if s = .time then some ([],t) else collect hint s false t
  let (b,t) ← if s = .time ∨ s = .dateTime then collect bool s true t else some ([],t)
  return (⟨s,d,b⟩,t)

def helper (s : Shape) (time : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word (labelOf time),.lp,.word "result",.comma,
    .word "field",.comma] ts
  let t ← if time then take [.word "value",.comma] t else some t
  let t ← take [.word (key time),.rp,.lc,.word "let"] t
  let t ← if time then take [.word "present"] t else
    take [.lb,.word "searchValue",.comma,.word "present",.rb] t
  let t ← take [.eq,.word (keyName s time),.lb,.word (key time),.rb,.lb,.word "field",.rb,.semi,
    .word "let",.word "verb",.eq,.word "present",.word "?",.str (ascii "should"),.colon,
    .str (ascii "should not"),.semi] t
  take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,.word "includes",
    .lp,.word (if time then "value" else "searchValue"),.rp,.comma,.word "present",.comma,
    dynamic time,.rp,.semi,.rc] t

def helpers (s : Shape) (ts : Tokens) : Option Tokens := do
  let t ← if s = .time then some ts else helper s false ts
  if s = .time ∨ s = .dateTime then helper s true t else some t

end JsProof.Test262.IntlTemporalStyle
