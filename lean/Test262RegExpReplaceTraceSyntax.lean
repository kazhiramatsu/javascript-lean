import Test262RegExpReplaceTraceHeader
import Test262RegExpSplitTraceSyntax

/-! Read fresh array-backed proxies with the optional second value. Use
the same sparse-array and UTF-16 scanners as the split trace. The only
function-valued replacement binds an explicit monitored rest function. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpReplaceTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace
open RegExpSplitTrace (Source left eat spelling quoted small array numbered same logged)

def proxy (cs : List Char) : Option (Match × List Char) := do
  let (values,t) ← array quoted none (← eat "P(" cs)
  guard (!values.isEmpty)
  let (index,rest) ← small (left (← eat "," (left t)))
  if let some endArg := eat ")" (left rest) then return (⟨values,some index,none⟩,endArg)
  let (second,tail) ← quoted (left (← eat "," (left rest)))
  return (⟨values,some index,some second⟩,← eat ")" (left tail))

def reply (cs : List Char) : Option (Reply × List Char) := do
  if let some rest := eat "null" cs then return (.miss,rest)
  let (m,rest) ← proxy cs
  return (.fresh m,rest)

inductive Item where
  | trivia | fixed (s : String) | reset | stop
  | target (s : Text) | global (b : Bool) | unicode (b : Bool)
  | responses (xs : List Reply)
  | recorded (values : List (Option Nat))
  | writes (values : List (Option Nat))
  | arity (n : Nat)
  | arg (i : Nat) (text : Text)
  | position (n : Nat)
  | returns (s : Text)
  | call (first : Bool) (literal : Option Text)
  | noSetter | log
  | output (s : Text)
  | part (s : Text) (more : Bool)
  deriving Lean.ToExpr, Repr

abbrev Program := List Item

def assigned (name : String) (read : Source α) (k : α → Item)
    (cs : List Char) : Option Item := do
  let t ← eat "=" (left (← eat name cs))
  let (x,rest) ← read (left t)
  guard (spelling ";" (left rest))
  return k x

def boolean (cs : List Char) : Option (Bool × List Char) := do
  if let some t := eat "true" cs then return (true,t)
  return (false,← eat "false" cs)

def assertion (name : String) (read : Source α) (k : α → Item)
    (cs : List Char) : Option Item := do
  let (x,t) ← read (← eat ("assert.sameValue(" ++ name ++ ", ") cs)
  guard (spelling ");" t)
  return k x

def checkArg (cs : List Char) : Option Item := do
  let t ← eat "assert.sameValue(args" cs
  if (eat ".length" t).isSome then return ← assertion "args.length" small .arity cs
  let (n,rest) ← small (← eat "[" t)
  guard (n ≤ 3)
  let rhs ← eat "], " rest
  if n = 3 then
    let (v,last) ← small rhs
    guard (spelling ");" last)
    return .position v
  else
    let (s,last) ← quoted rhs
    guard (spelling ");" last)
    return .arg n s

def replacement (declared : Bool) (cs : List Char) : Option Item := do
  let rest ← eat operation cs
  if spelling "replaceFunc);" rest then return .call declared none
  let (s,t) ← quoted rest
  guard (spelling ");" t)
  return .call declared (some s)

def statement (cs : List Char) : Option Item := do
  match cs with
  | 't'::_ => assigned "target" quoted .target cs
  | 'g'::_ => assigned "global" boolean .global cs
  | 'u'::_ => assigned "unicode" boolean .unicode cs
  | 'e'::_ => assigned "execResult" (array reply none) .responses cs
  | 'l'::_ =>
    if (eat "lastIndexResult" cs).isSome then
      assigned "lastIndexResult" (array numbered (some none)) .recorded cs
    else assigned "lastIndexExpected" (array numbered (some none)) .writes cs
  | 'r'::_ =>
    if spelling "reset();" cs then return .reset
    if let some t := eat "return " cs then
      let (s,rest) ← quoted t
      guard (spelling ";" rest)
      return .returns s
    replacement false cs
  | 'v'::_ => replacement true (← eat "var " cs)
  | 's'::_ =>
    guard (spelling "stopObserve();" cs)
    return .stop
  | 'a'::_ =>
    if spelling (same "arraySetterObserved" "false") cs then return .noSetter
    if spelling "assert.sameValue(log," cs then return .log
    if let some arg := checkArg cs then return arg
    assertion "ret" quoted .output cs
  | '"'::_ =>
    let (s,tail) ← quoted cs
    if spelling " +" tail then return .part s true
    guard (spelling ");" tail)
    return .part s false
  | _ => none

def line (s : String) : Option Item := do
  let raw := bytes s
  guard (raw.all (fun c => c == '\t' || (32 ≤ c.toNat && c.toNat < 127)))
  let cs := left raw
  if cs.isEmpty || (eat "//" cs).isSome then return .trivia
  return (statement cs).getD (.fixed s)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.RegExpReplaceTrace
