import Test262TemporalStyleCheckRun

/-!
Read the complete table and each call independently. Only templates referring to the bound variables are admitted. A token for a decimal BigInt retains its distinction from a Number and cannot be confused with the separator-free token sequence.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStyleCheck
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm text)
open TemporalTypes (Available TypeErrorInfo)
open TemporalIntlCalendar (ErrorReady)
open TemporalLocaleFormat (Bag KeyPart LocaleArg Call Live Prepare componentValue)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalStringPrecision (Saved Bound bound)
open TemporalLex (Reader take word string)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Part Style)

abbrev Tokens := TemporalLex.Tokens
abbrev token := Runtime.Lexeme

def lexAll (s : String) : Result Tokens :=
  match TemporalDurationLimit.tokens s with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported locale style token"

def partName (p : Part) := (KeyPart.component p).name

def parts : List Part :=
  [.year,.month,.day,.hour,.minute,.second,.shortZone,.shortWeekday,.shortEra,
   .shortPeriod,.fractionalThree]

def part : Reader Part := fun ts => do
  let (s,t) ← string ts
  let p ← parts.find? (fun p => ascii (partName p) == s)
  return (p,t)

def spelling : Part → token
  | .shortZone | .shortWeekday | .shortEra | .shortPeriod => .str (ascii "short")
  | .fractionalThree => .number 3
  | _ => .str (ascii "numeric")

def denotation : token → Option V
  | .str s => some (text s)
  | .number n => some (.primitive (.number (.ofNat n)))
  | _ => none

theorem value (p : Part) : denotation (spelling p) = some (componentValue p) := by
  cases p <;> rfl

def element (pair : Bool) : Reader Part := fun ts => do
  if pair then
    let (p,t) ← part (← take [.lb] ts)
    return (p,← take [.comma,spelling p,.rb] t)
  part ts

def list (pair : Bool) : Nat → Reader (List Part)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (p,t) ← element pair ts
    if let some t := take [.rb] t then return ([p],t)
    let (ps,t) ← list pair n (← take [.comma] t)
    return (p::ps,t)

def decl : List token := [.word "const",.word "conflictingOptions",.eq,.lb]

def receiver : Reader (String × Input × Calendar) := fun ts => do
  let t ← take [.word "const"] ts
  if let some t := take [.word "calendar",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
      .lp,.str (ascii "en"),.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "calendar",.semi,
      .word "const"] t then
    let (id,t) ← word t
    guard (id = "ym" ∨ id = "md")
    let (f,t) ← TemporalLex.family (← take [.eq,.word "new"] t)
    guard (f = .monthDay ∨ f = .yearMonth)
    let (x,t) ← TemporalConstruct.literal (← take [.lp] t)
    let (y,t) ← TemporalConstruct.literal (← take [.comma] t)
    return ((id,⟨f,[x,y]⟩,.resolved .english),← take [.comma,.word "calendar",.rp,.semi] t)
  let (id,t) ← word t
  guard (["date","time","instant","datetime"].contains id)
  let (input,t) ← TemporalConstruct.construct (← take [.eq] t)
  guard (input.family ≠ .duration)
  return ((id,input,.iso),← take [.semi] t)

def beginThrow : List token :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc]

def beginCall (id : String) : List token :=
  [.word id,.dot,.word "toLocaleString",.lp,.str (ascii "en"),.comma,.lc]

def style : Reader Choice := fun ts => do
  let (k,t) ← word ts
  let c ← if k = "dateStyle" then some Choice.date else if k = "timeStyle" then some .time else none
  return (c,← take [.colon] t)

def shortCall (id : String) : Reader Choice := fun ts => do
  let (c,t) ← style (← take (beginCall id) ts)
  return (c,← take [.str (ascii "short"),.rc,.rp] t)

def initial (id : String) : Reader Probe := fun ts => do
  if let some t := take beginThrow ts then
    let (c,t) ← shortCall id t
    return (one c true,← TemporalLex.endTest (← take [.semi,.rc] t))
  if let some t := take (TemporalLocaleFormat.same ++ [.word "typeof"]) ts then
    let (c,t) ← shortCall id t
    return (one c false,← take [.comma,.str (ascii "string"),.rp,.semi] t)
  let (c,t) ← shortCall id ts
  return (one c false,← take [.semi] t)

def computed (id : String) (pair : Bool) : Reader Choice := fun ts => do
  let v : token := if pair then .word "value" else .str (ascii "numeric")
  let t ← take (beginCall id ++ [.lb,.word "option",.rb,.colon,v,.comma]) ts
  style t

def failed (id : String) (pair : Bool) : Reader Choice := fun ts => do
  let (c,t) ← computed id pair (← take beginThrow ts)
  let (s,t) ← word (← take [.str (ascii "short"),.rc,.rp,.semi,.rc,.comma] t)
  let simple := "${option} conflicts with " ++ c.name
  let detailed := id ++ ".toLocaleString(\"en\", { ${option}: \"${value}\",  " ++ c.name ++
    ": \"short\" }) throws TypeError"
  guard (s = TemporalInfinity.mark simple ∨ (pair = true ∧ s = TemporalInfinity.mark detailed))
  return (c,← take [.rp,.semi] t)

def absent (id : String) (pair : Bool) (k : Choice) (ts : Tokens) : Option Tokens := do
  let (c,t) ← computed id pair ts
  guard (c = k)
  take [.word "undefined",.rc,.rp,.semi] t

def table (ts : Tokens) : Option Program := do
  let pair := (take [.lb] ts).isSome
  let (ps,t) ← list pair 12 ts
  guard (!ps.isEmpty)
  let ((id,input,cal),t) ← receiver (← take [.semi] t)
  let (a,t) ← initial id t
  let (b,t) ← initial id t
  let binder : List token := if pair then [.lb,.word "option",.comma,.word "value",.rb] else [.word "option"]
  let t ← take ([Runtime.Lexeme.word "for",.lp,.word "const"] ++ binder ++
    [.word "of",.word "conflictingOptions",.rp,.lc]) t
  let (x,t) ← failed id pair t
  let (styles,t) := match failed id pair t with
    | some (y,t) => ([x,y],t)
    | none => ([x],t)
  let t ← absent id pair .date t
  let [] ← take [.rc] (← absent id pair .time t) | none
  return ⟨id,input,cal,.loop pair ps [a,b] styles⟩

end JsProof.Test262.TemporalStyleCheck
