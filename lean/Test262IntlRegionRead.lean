import Test262IntlRegionLex
import ObjectIntlRegionFallback

/-!
Read each array member independently, retaining the input and
the comparison tag as distinct records. No template substitution
in this fragment calls arbitrary code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRegion
open Values Objects


open Intl.Region
open PromiseMethod (Reader take sameLine)

inductive Program where
  | find (service : ServicePart) (source : Intl.Region.Source) (items : List Candidate)
  | levels (service : ServicePart) (items : List Pair)
  | contrasts (items : List Compare)
  deriving Repr, Lean.ToExpr

namespace Read

def api : Tokens → Option ServicePart
  | [] => none
  | ⟨.word "getCalendars",_⟩::_ => some .calendar
  | ⟨.word "getHourCycles",_⟩::_ => some .hours
  | ⟨.word "getWeekInfo",_⟩::_ => some .week
  | _::ts => api ts

def method : ServicePart → String
  | .calendar => "getCalendars"
  | .hours => "getHourCycles"
  | .week => "getWeekInfo"

def testName (s : ServicePart) := if s = .week then "weekInfoEqual" else "compareArray"

def equality (s : ServicePart) (ts : Tokens) : Option Tokens := do
  if s ≠ .week then return ts
  let t ← take [.word "function",.word "weekInfoEqual",.lp,.word "a",.comma,.word "b",.rp,.lc,
    .word "return"] ts
  guard (sameLine t)
  take [.word "a",.dot,.word "firstDay",.same,.word "b",.dot,.word "firstDay",.both,
    .word "compareArray",.lp,.word "a",.dot,.word "weekend",.comma,.word "b",.dot,
    .word "weekend",.rp,.semi,.rc] t

def text : Reader Text
  | ⟨.str x,_⟩::ts => some (x,ts)
  | _ => none

def listOf {α : Type} (read : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (x,tail) ← read ts
    if let ⟨.rb,_⟩::t := tail then return ([x],t)
    let (xs,t) ← listOf read n (← take [.comma] tail)
    return (x::xs,t)

def array {α : Type} (read : Reader α) (ts : Tokens) : Option (List α × Tokens) := do
  let (x::xs,t) ← listOf read (ts.length+1) (← take [.lb] ts) | none
  return (x::xs,t)

def likely (s : ServicePart) : Reader Candidate := fun ts => do
  let (r,tail) ← text ts
  return (← languageCase s r,tail)

def tags (s : ServicePart) (kind : Intl.Region.Source) : Reader Candidate := fun ts => do
  let (x,t) ← text (← take [.lb] ts)
  let (y,t) ← text (← take [.comma] t)
  return (← paired s kind x y,← take [.rb] t)

def level : Reader Pair := fun ts => do
  let (_,t) ← text (← take [.lc,.word "description",.colon] ts)
  let (x,t) ← text (← take [.comma,.word "locale",.colon] t)
  let (r,t) ← text (← take [.comma,.word "region",.colon] t)
  return (← entry x r,← take [.rc] t)

def compareEntry : Reader Compare := fun ts => do
  let (r,t) ← text (← take [.lc,.word "region",.colon] ts)
  let (a,t) ← text (← take [.comma,.word "languages",.colon,.lb] t)
  let (b,t) ← text (← take [.comma] t)
  let region := r.map Intl.Language.lower
  guard (territory region && validLanguage a && validLanguage b)
  return (⟨region,a,b⟩,← take [.rb,.rc] t)

def newLocale : List Runtime.Lexeme :=
  [.word "new",.word "Intl",.dot,.word "Locale",.lp]

def constant (x : String) : List Runtime.Lexeme := [.word "const",.word x,.eq]

def call (s : ServicePart) : List Runtime.Lexeme := [.dot,.word (method s),.lp,.rp]

end Read
end JsProof.Test262.IntlRegion
