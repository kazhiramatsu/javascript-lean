import Test262TemporalLocaleFormatSyntax

/-!
The formatter and each method call have independent locale and
option readers. A resolved calendar is the final argument of a partial
date. The explicit UTC format lists all six numeric components.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def allowed (id : String) :=
  ["duration","instant","time","datetime","date","pmd","pym","monthday","yearmonth"].contains id

def receiver (calendar : Bool) (ts : Tokens) : Option (String × Input × Tokens) := do
  let (id,t) ← word ts
  guard (allowed id)
  let t ← take [.eq] t
  if calendar then
    let (f,t) ← TemporalLex.family (← take [.word "new"] t)
    let (a,t) ← TemporalConstruct.literal (← take [.lp] t)
    let (b,t) ← TemporalConstruct.literal (← take [.comma] t)
    return (id,⟨f,[a,b]⟩,← take [.comma,.word "calendar",.rp,.semi] t)
  let (input,t) ← TemporalConstruct.construct t
  return (id,input,← take [.semi] t)

def componentList : List Runtime.Lexeme :=
  [.lc,.word "year",.colon,.str (ascii "numeric"),.comma,
    .word "month",.colon,.str (ascii "numeric"),.comma,
    .word "day",.colon,.str (ascii "numeric"),.comma,
    .word "hour",.colon,.str (ascii "numeric"),.comma,
    .word "minute",.colon,.str (ascii "numeric"),.comma,
    .word "second",.colon,.str (ascii "numeric"),.comma,
    .word "timeZoneName",.colon,.str (ascii "short"),.comma,
    .word "timeZone",.colon,.str (ascii "UTC"),.comma,.rc]

def formatter (ts : Tokens) : Option (LocaleArg × Bag × Tokens) := do
  let t ← take [.word "const",.word "defaultFormatter",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp] ts
  let (loc,t) ← if let some t := take [.lb,.rb] t then pure (LocaleArg.emptyArray,t)
    else pure (LocaleArg.en,← take [.str (ascii "en")] t)
  if let some t := take [.rp,.semi] t then return (loc,.absent,t)
  let t ← take [.comma] t
  let (b,t) ← if let some t := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] t
    then pure (Bag.emptyNull,t) else pure (Bag.zoned,← take componentList t)
  return (loc,b,← take [.rp,.semi] t)

def options (ts : Tokens) : Option (Bag × Tokens) := do
  if let some t := take [.word "undefined"] ts then return (.missing,t)
  let (k,t) ← word (← take [.lc] ts)
  let t ← take [.colon] t
  if k = "calendar" then return (.iso,← take [.str ISO.isoId,.rc] t)
  let (s,t) ← if let some t := take [.word "undefined"] t then pure (none,t)
    else pure (some Style.short,← take [.str (ascii "short")] t)
  let b ← match k with
    | "dateStyle" => some (Bag.date s)
    | "timeStyle" => some (Bag.time s)
    | _ => none
  return (b,← take [.rc] t)

def method (id result : String) (ts : Tokens) : Option (Call × Tokens) := do
  let t ← take [.word id,.dot,.word "toLocaleString",.lp] ts
  if let some t := take [.rp] t then return (⟨.absent,.absent,result⟩,t)
  let (arg,t) ← if let some t := take [.word "undefined"] t then pure (LocaleArg.missing,t)
    else pure (LocaleArg.en,← take [.str (ascii "en")] t)
  if let some t := take [.rp] t then return (⟨arg,.absent,result⟩,t)
  let (b,t) ← options (← take [.comma] t)
  return (⟨arg,b,result⟩,← take [.rp] t)

def same := [Runtime.Lexeme.word "assert",.dot,.word "sameValue",.lp]

def typed (id : String) (ts : Tokens) : Option (Call × Tokens) := do
  let (a,t) ← method id "" (← take (same ++ [.word "typeof"]) ts)
  return (a,← take [.comma,.str (ascii "string"),.rp,.semi] t)

def equalCall (id : String) (ts : Tokens) : Option (Call × Tokens) := do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["actual","actualDate","actualTime","actualExplicit","actualImplicit"].contains name)
  let (a,t) ← method id name (← take [.eq] t)
  let (_,t) ← string (← take ([.semi] ++ same ++ [.word name,.comma,.word "expected",.comma]) t)
  return (a,← take [.rp,.semi] t)

end JsProof.Test262.TemporalLocaleFormat
