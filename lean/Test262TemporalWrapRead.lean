import Test262TemporalWrapLex

/-!
Declarations and assertions are parsed in source order. Both braces
of the for-of must close separately from the surrounding lexical block.
Each operand preserves its original bag, options flag or local name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


namespace Parser
open TemporalLex (Tokens take string)
open TemporalMove.Parser (date operand calendar options)
open TemporalDistance (method expected)

def entry (c : Context) (iter : Bool) (ts : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp] ts
  let (a,t) ← operand (date c.p.kind) t
  let t ← take [.dot,.word (method c.sub),.lp] t
  let (b,t) ← operand (date c.p.kind) t
  let t ← take [.comma,.lc,.word "largestUnit"] t
  let (unit,t) ← if iter then some (none,t) else do
    let (s,t) ← string (← take [.colon] t)
    pure (some s,t)
  let (out,t) ← expected (← take [.rc,.rp] t)
  let t ← take [.comma] t
  let (msg,t) ← string (← if iter then take [.word "#unitMessage"] t else some t)
  return (⟨a,b,out,unit,msg⟩,← take [.rp,.semi] t)

def assertions (c : Context) (iter : Bool) : Nat → Tokens → Option (List Assertion)
  | 0,_ => none
  | n+1,ts => do
    if let some [] := take (if iter then [.rc,.rc] else [.rc]) ts then return []
    let (x,t) ← entry c iter ts
    return x::(← assertions c iter n t)

def block (c : Context) : Nat → Tokens → Option Block
  | 0,_ => none
  | n+1,ts => do
    if (take [.word "const"] ts).isSome then
      let (.date k x,t) ← TemporalMove.Parser.statement c ts | none
      let b ← block c n t
      return {b with dates := (k,x)::b.dates}
    if let some t := take [.word "for",.lp,.word "const",.word "largestUnit",.word "of",
        .lb,.str (GeneratorMeta.ascii "years"),.comma,.str (GeneratorMeta.ascii "months"),
        .rb,.rp,.lc] ts then
      return ⟨[],true,← assertions c true 32 t⟩
    return ⟨[],false,← assertions c false 32 ts⟩

def program (c : Context) (ts : Tokens) : Option Part := do
  if let some t := take [.lc] ts then return .body (← block c 16 t)
  let (system,t) ← calendar ts
  guard (system = c.p.system.name)
  if t.isEmpty then return .intro false
  let [] ← options t | none
  return .intro true

end Parser

def read (c : Context) (s : String) : Option Part :=
  Parser.scan (s.utf8ByteSize+1) false (bytes s) >>= Parser.program c

def chunks (c : Context) (body : String) : Option (Array (String × Part)) := do
  let mut parts := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    if parts.isEmpty && line.trimAscii == "{".toSlice then
      let text := String.intercalate "\n" pending.reverse
      parts := parts.push (text,← read c text)
      pending := []
    pending := line :: pending
    if line.trimAscii != "}".toSlice then continue
    let text := String.intercalate "\n" pending.reverse
    let some item := read c text | continue
    parts := parts.push (text,item)
    pending := []
  if pending.isEmpty then return parts
  let some (prev,_) := parts.back? | none
  let last := prev ++ "\n" ++ String.intercalate "\n" pending.reverse
  return parts.pop.push (last, ← read c last)

end JsProof.Test262.TemporalWrap
