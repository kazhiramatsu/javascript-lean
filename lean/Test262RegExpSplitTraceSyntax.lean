import Test262RegExpSplitTraceHeader

/-! A literal array reader with holes and a trailing comma.
Backtick strings have no substitutions. Only the shared text scanner
decodes escapes. No projected value is read from an expected array. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpSplitTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

abbrev Source (α : Type) := List Char → Option (α × List Char)

def cut : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | c::cs,d::ds => if c = d then cut cs ds else none
  | _,_ => none

def eat (s : String) := cut (bytes s)

def quoted : Source Text
  | '"'::cs => Text.quoted '"' cs
  | _ => none

def small : Source Nat
  | c::cs =>
    if !c.isDigit then none else
    match cs with
    | d::more =>
      if d.isDigit then
        if c == '0' then none else some (10*(c.toNat-48)+d.toNat-48,more)
      else some (c.toNat-48,cs)
    | [] => some (c.toNat-48,[])
  | _ => none

def cells (read : Source α) (hole : Option α) : Nat → List α → Source (List α)
  | 0,_,_ => none
  | n+1,rev,cs => do
    match left cs with
    | ']'::rest => return (rev.reverse,rest)
    | ','::rest => cells read hole n ((← hole)::rev) rest
    | other =>
      let (a,t) ← read other
      match left t with
      | ']'::rest => return ((a::rev).reverse,rest)
      | ','::rest => cells read hole n (a::rev) rest
      | _ => none

def array (read : Source α) (hole : Option α) : Source (List α)
  | '['::cs => cells read hole 32 [] cs
  | _ => none

def numbered : Source (Option Nat) := fun s => do
  let (n,t) ← small s
  return (some n,t)

def proxy (cs : List Char) : Option (Match × List Char) := do
  let (values,t) ← array quoted none (← eat "P(" cs)
  guard (!values.isEmpty)
  return (⟨values,none,none⟩,← eat ")" t)

def reply (cs : List Char) : Option (Reply × List Char) := do
  if let some t := eat "null" cs then return (.miss,t)
  if let some t := eat "E" cs then return (.alias,t)
  let (m,t) ← proxy cs
  return (.fresh m,t)

inductive Field where
  | flags | expected | target
  deriving Lean.ToExpr, Repr

inductive Item where
  | trivia
  | fixed (source : String)
  | reset
  | field (f : Field) (s : Text)
  | alias (m : Match)
  | execResults (xs : List Reply)
  | recorded (xs : List (Option Nat))
  | writes (xs : List (Option Nat))
  | call (declared : Bool)
  | noSetter
  | json (s : Text)
  | log
  | part (s : Text) (more : Bool)
  | stop
  deriving Lean.ToExpr, Repr

abbrev Program := List Item

def assigned (name : String) (read : Source α) (k : α → Item)
    (cs : List Char) : Option Item := do
  let rest ← eat "=" (left (← eat name cs))
  let (x,t) ← read (left rest)
  guard (spelling ";" (left t))
  return k x

def template : Nat → Text → Source Text
  | 0,_,_ | _+1,_,[] => none
  | n+1,rev,c::cs => do
    if c == '`' then return (rev.reverse,cs)
    if c == '$' then none else
      let (piece,k) ← Text.chunk c cs
      template n (piece.reverse ++ rev) (cs.drop k)

def jsonLine (cs : List Char) : Option Item := do
  let t ← eat "assert.sameValue(JSON.stringify(ret), `" cs
  let (s,rest) ← template t.length [] t
  guard (spelling ");" rest)
  return .json s

def part (cs : List Char) : Option Item := do
  let (s,t) ← quoted cs
  if spelling " +" t then return .part s true
  guard (spelling ");" t)
  return .part s false

def fieldLine (cs : List Char) : Option Item := do
  match cs with
  | 't'::_ => assigned "target" quoted (.field .target) cs
  | 'f'::_ => assigned "flags" quoted (.field .flags) cs
  | 'e'::'x'::'p'::_ => assigned "expectedFlags" quoted (.field .expected) cs
  | 'e'::_ => assigned "execResult" (array reply none) .execResults cs
  | 'l'::_ =>
    if (eat "lastIndexResult" cs).isSome then
      assigned "lastIndexResult" (array numbered (some none)) .recorded cs
    else assigned "lastIndexExpected" (array numbered (some none)) .writes cs
  | 'v'::_ => assigned "var E" proxy .alias cs
  | _ => none

def statement (cs : List Char) : Option Item := do
  if let some field := fieldLine cs then return field
  match cs with
  | '"'::_ => part cs
  | 'r'::_ =>
    if spelling "reset();" cs then return .reset
    guard (spelling operation cs)
    return .call false
  | 'v'::_ =>
    guard (spelling ("var " ++ operation) cs)
    return .call true
  | 's'::_ =>
    guard (spelling "stopObserve();" cs)
    return .stop
  | 'a'::_ =>
    if spelling (same "arraySetterObserved" "false") cs then return .noSetter
    if spelling "assert.sameValue(log," cs then return .log
    jsonLine cs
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

end JsProof.Test262.RegExpSplitTrace
