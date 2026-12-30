import Test262TemporalMonthCapTypes

/-!
The two tuple encodings share a binder, but only one evaluates a
default initializer. Each row consumes its own delimiters and a final
comma is allowed only at the outer array boundary.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take arrow string)
open TemporalMerge.Parser (monthCode unsigned)

def tableName : Kind → String
  | .group d => "monthsWith" ++ toString d ++ "Days"
  | .regular => "regularMonthCodes"
  | .pairs true => "monthsWith30Days"
  | .pairs false => "allMonths"
  | .lunar | .leap _ => "monthCodesWithYears"
  | _ => ""

def entry (k : Kind) (ts : Tokens) : Option (Entry × Tokens) := do
  match k with
  | .pairs fallback =>
    let (c,t) ← monthCode (← take [.lb] ts)
    if let some u := take [.comma] t then
      let (y,t) ← unsigned u
      return (⟨c,some y⟩,← take [.rb] t)
    guard fallback
    return (⟨c,none⟩,← take [.rb] t)
  | .lunar | .leap _ =>
    let key := if k = .lunar then "referenceYear30" else "referenceYear"
    let (c,t) ← monthCode (← take [.lc,.word "monthCode",.colon] ts)
    let (y,t) ← unsigned (← take [.comma,.word key,.colon] t)
    return (⟨c,some y⟩,← take [.rc] t)
  | _ =>
    let (c,t) ← monthCode ts
    return (⟨c,none⟩,t)

def entries (k : Kind) : Nat → Reader (List Entry)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (a,t) ← entry k ts
    if let some u := take [.rb,.semi] t then return ([a],u)
    let t ← take [.comma] t
    if let some u := take [.rb,.semi] t then return ([a],u)
    let (xs,t) ← entries k fuel t
    return (a::xs,t)

def table (k : Kind) (ts : Tokens) : Option (List Entry × Tokens) := do
  let t ← take [.word "const",.word (tableName k),.eq,.lb] ts
  entries k 32 t

def calendar (ts : Tokens) : Option (Civil.System × Tokens) := do
  let (s,t) ← TemporalLex.name (← take [.word "const",.word "calendar",.eq] ts)
  return (← Civil.ofName s,← take [.semi] t)

def beginLoop (k : Kind) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp] ts
  let t ← match k with
    | .lunar => take [.word "const",.lc,.word "monthCode",.comma,.word "referenceYear30",.rc] t
    | .leap _ => take [.word "let",.lc,.word "monthCode",.comma,.word "referenceYear",.rc] t
    | .pairs fallback => do
      let t ← take [.word "const",.lb,.word "monthCode",.comma,.word "referenceYear30"] t
      let t ← if fallback then take [.eq,.number 1972] t else some t
      take [.rb] t
    | _ => take [.word "const",.word "monthCode"] t
  take [.word "of",.word (tableName k),.rp,.lc] t

end JsProof.Test262.TemporalMonthCap
