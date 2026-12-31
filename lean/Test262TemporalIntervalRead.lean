import Test262TemporalDistance

/-!
Read date declarations, aliases and duration checks. A variable assignment and its subsequent assertion form a single fragment so that no intervening expression can go unchecked.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInterval
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span Start)
open TemporalDay (Extension same grow Initialized bound Pending)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove (Context Store State storedDate Operand)
open TemporalDistance (Call method compute Host Live)
open TemporalLex (Tokens take string)

def scratch := key "duration"

inductive Source where
  | date (value : Start)
  | alias (name : Key)
  deriving Lean.ToExpr

structure Binding where
  name : Key
  source : Source
  deriving Lean.ToExpr

inductive Save where
  | inline | declare | update
  deriving Lean.ToExpr

inductive Action where
  | plain (binding : Binding)
  | assertion (mode : Save) (call : Call)
  deriving Lean.ToExpr

namespace Parser
open TemporalMove.Parser (reference dateFor)

def binding (c : Context) (ts : Tokens) : Option Action := do
  let (id,t) ← reference ts
  let t ← take [.eq] t
  if let some (start,u) := dateFor c.p t then
    let [] ← take [.semi] u | none
    return .plain ⟨id,.date start⟩
  let (old,t) ← reference t
  let [] ← take [.semi] t | none
  return .plain ⟨id,.alias old⟩

def opening := take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp]

def assertion (c : Context) (mode : Save) (ts : Tokens) : Option Action := do
  let (a,t) ← reference ts
  let (b,t) ← reference (← take [.dot,.word (method c.sub),.lp] t)
  let (x,t) ← string (← take [.comma,.lc,.word "largestUnit",.colon] t)
  let t ← take [.rc,.rp] t
  let t ← match mode with
    | .inline => some t
    | _ => do take [.word "duration"] (← opening (← take [.semi] t))
  let (out,t) ← TemporalDistance.expected t
  let (_,t) ← string (← take [.comma] t)
  let [] ← take [.rp,.semi] t | none
  return .assertion mode ⟨.named a,.named b,x,out⟩

end Parser

def read (c : Context) (s : String) : Option Action := do
  guard (c.p.system = .iso)
  let .ok ts := TemporalLex.lexAll s | none
  if let some t := take [.word "const"] ts then return ← Parser.binding c t
  if let some t := Parser.opening ts then return ← Parser.assertion c .inline t
  if let some t := take [.word "var",.word "duration",.eq] ts then
    return ← Parser.assertion c .declare t
  Parser.assertion c .update (← take [.word "duration",.eq] ts)

def context (body : String) : Option Context := do
  let c ← TemporalMove.context body true
  return {c with sub := body.contains ".since("}

def chunks (c : Context) (body : String) : Option (Array (String × Action)) := do
  let mut parts := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    if !line.contains ';' then continue
    let text := String.intercalate "\n" pending.reverse
    let some item := read c text | continue
    parts := parts.push (text,item)
    pending := []
  if pending.isEmpty then return parts
  let some (prev,_) := parts.back? | none
  let last := prev ++ "\n" ++ String.intercalate "\n" pending.reverse
  return parts.pop.push (last, ← read c last)

end JsProof.Test262.TemporalInterval
