import Test262TemporalPartialProgram

/-!
Parse each argument and message in source order. Only two template
productions are supported, matched through the closing delimiter.
A call and an assertion each consume their own closing parenthesis.
The assertion arrow may not cross a line terminator.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
open TemporalLex (Reader take word string arrow)
abbrev Tokens := TemporalLex.Tokens

def snippet (s : String) (cs : List Char) : Option (List Char) :=
  let pat := bytes s
  if cs.take pat.length = pat then some (cs.drop pat.length) else none

def label (cs : List Char) : Option (Nat × List Char) := do
  if let some t := snippet "Does not support ${typeof argument}`" cs then return (1,t)
  let t ← snippet "bad argument (${bad})`" cs
  return (2,t)

def lexAll (source : String) : Result Tokens :=
  match TemporalInvalid.scanWith label (source.utf8ByteSize + 1) false (bytes source) with
  | none => reject "syntax" "unsupported partial update token"
  | some ts => .ok ts

def safe (a : Atom) :=
  match a with
  | .int z => decide (z.natAbs ≤ 2^53)
  | .text _ => true
  | _ => false

def argument (name : String) (ts : Tokens) : Option (Argument × Tokens) := do
  if let some t := take [.word name] ts then return (.self,t)
  if let some t := take [.lb,.rb] ts then return (.array,t)
  if let some t := take [.lc,.rc] ts then return (.record [],t)
  if let some (xs,t) := TemporalTypes.Read.literal ts then
    guard (xs.all (fun x => safe x.2) && TemporalTypes.admissible TemporalTypes.parts xs)
    return (.record xs,t)
  if let some ((f,s),t) := TemporalRelations.Parser.source ts then return (.fresh f s,t)
  let (v,t) ← TemporalTypes.Read.sample ts
  return (.sample v,t)

def assertion (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  take [.word name,.dot,.word "with",.lp] (← arrow t)

def directArgs (name : String) : Nat → Reader (List Argument)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := assertion name ts then
      let (a,t) ← argument name t
      let t ← TemporalLex.endTest (← take [.rp] t)
      let (args,t) ← directArgs name n t
      return (a::args,t)
    return ([],ts)

def row (name : String) (s : Style) (ts : Tokens) : Option (Row × Tokens) := do
  if s = .destructure then
    let (a,t) ← argument name (← take [.lb] ts)
    if let some rest := take [.rb] t then return (⟨a,none⟩,rest)
    let (msg,t) ← string (← take [.comma] t)
    return (⟨a,some msg⟩,← take [.rb] t)
  let (v,t) ← TemporalTypes.Read.sample ts
  return (⟨.sample v,none⟩,t)

def readRows (name : String) (s : Style) : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (a,t) ← row name s ts
    if let some rest := take [.rb,.semi] t then return ([a],rest)
    let (xs,t) ← readRows name s n (← take [.comma] t)
    return (a::xs,t)

end JsProof.Test262.TemporalPartial
