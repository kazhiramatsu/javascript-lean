import Test262TemporalRowsSyntax

/-!
Recognize two loop bodies and their lexical bindings. The only
interpolated expression allowed by the template reader is the local
monthCode. Plain messages cannot introduce reads or calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

namespace Parser
open TemporalLex (take word family)
open TemporalMerge.Parser (number unsigned fixedClock)
open TemporalMove.Parser (method opening close)
open TemporalSeries.Parser (observation rows)

-- An optional second assertion must use the same receiver and amount.
def closing (c : Context) (source arg : Key) (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.rc] ts then return (false,t)
  let (base,t) ← ident (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ts)
  guard (base = source)
  let (name,t) ← TemporalMove.Parser.reference (← method c t)
  guard (name = arg)
  let t ← take [.comma,.word "options",.rp,.semi,.rc,.comma,.word "#monthMessage",.rp,.semi,.rc] t
  return (true,t)

def each (c : Context) (ts : Tokens) : Option (Loop × Tokens) := do
  let (xs,t) ← triples 16 (← take [.lb] ts)
  let t ← take [.dot,.word "forEach",.lp,.word "function",.lp,.lb,.word "months",.comma,
    .word "month",.comma,.word "monthCode",.rb,.rp,.lc] t
  let (base,t) ← ident (← opening c t)
  let (opt,t) ← close (← take [.word "months"] (← method c t))
  let (v,t) ← observation c.p.kind true t
  let (paired,t) ← closing c base (key "months") t
  return (⟨.each,base,xs,opt,v,paired⟩,← take [.rp,.semi] t)

def codes (c : Context) (ts : Tokens) : Option (Loop × Tokens) := do
  let t ← take [.word "for",.lp,.word "const",.word "monthCode",.word "of",.lb] ts
  let (xs,t) ← rows false 16 t
  let (receiver,t) ← ident (← take [.rp,.lc,.word "const"] t)
  let (f,t) ← family (← take [.eq] t)
  guard (CalendarYear.ofFamily f = some c.p.kind)
  let (year,t) ← number (← take [.dot,.word "from",.lp,.lc,.word "year",.colon] t)
  let (day,t) ← unsigned (← take [.comma,.word "monthCode",.comma,.word "day",.colon] t)
  let t ← fixedClock c.p.kind (← take [.comma] t)
  let t ← take [.word "calendar",.rc,.comma,.word "options",.rp,.semi] t
  let (base,t) ← ident (← opening c t)
  guard (receiver = base)
  let (arg,t) ← ident (← method c t)
  guard (arg ≠ base)
  let (opt,t) ← close t
  let (v,t) ← observation c.p.kind false t
  let (paired,t) ← closing c base arg t
  return (⟨.codes year day,base,xs.map (Entry.mk arg),opt,v,paired⟩,t)

def action (c : Context) (ts : Tokens) : Option (Action × Tokens) := do
  if (take [.lb] ts).isSome then
    let (l,t) ← each c ts
    return (.loop l,t)
  if (take [.word "for"] ts).isSome then
    let (l,t) ← codes c ts
    return (.loop l,t)
  let (s,t) ← TemporalMove.Parser.statement c ts
  guard (supported s)
  return (.plain s,t)

end Parser

def read (c : Context) (s : String) : Option Action := do
  guard (c.p.kind ≠ .yearMonth)
  let ts ← TemporalSeries.lexAll s
  let (x,[]) ← Parser.action c ts | none
  return x

/-- Incomplete productions remain buffered. Only the kernel may accept
the proposed cuts, with their original newline separators. -/
def chunks (c : Context) (body : String) : Option (Array (String × Action)) := do
  let mut parts := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    if !line.contains ';' && !line.trimAsciiEnd.endsWith "}" then continue
    let text := String.intercalate "\n" pending.reverse
    let some item := read c text | continue
    parts := parts.push (text,item)
    pending := []
  if pending.isEmpty then return parts
  let some (prev,_) := parts.back? | none
  let last := prev ++ "\n" ++ String.intercalate "\n" pending.reverse
  return parts.pop.push (last, ← read c last)

end JsProof.Test262.TemporalRows
