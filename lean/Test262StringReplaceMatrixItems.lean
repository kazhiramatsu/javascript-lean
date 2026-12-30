import Test262StringReplaceMatrixCalls

/-! One complete statement or structural delimiter per significant line.
Every unrecognized token sequence is retained. It must match an exact
production of the enclosing block for a plan to exist. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

def slice (cs : Chars) : Option Piece := do
  let args ← eat "string.substring(" cs
  if exactLine "position, position + searchString.length);" args then return .found
  if exactLine "0, position);" args then return .before
  guard (exactLine "position + searchString.length);" args)
  return .after

def headOrWords (cs : Chars) : Option Item := do
  if let some test := mimic cs then return test
  let (v,tail) ← quoted cs
  if exactLine ": function(searchString, position, string) {" tail then return .openRow v
  return .words (← quotedList "," 64 [] cs)

def trial (cs : Chars) : Option Item := do
  let (s,tail) ← quoted (← eat "{ string: " cs)
  return .trial s (← value " }," (← eat ", pattern: " tail))

def dynamic (cs : Chars) : Option Item := do
  match cs with
  | 'a'::_ => assertion cs
  | '"'::_ => headOrWords cs
  | '['::_ | 'f'::_ | '}'::_ => hook cs
  | 'r'::_ =>
    let rest ← eat "return " cs
    if let some v := value ";" rest then return .constant v
    return .simple (← slice rest)
  | 'v'::_ => return .assign (← slice (← eat "var s = " cs))
  | '{'::_ => trial cs
  | 'c'::_ => return .emptyWords (← quotedList "];" 64 [] (← eat "const strings = [" cs))
  | 'p'::_ => return .pattern (← value "," (← eat "pattern: " cs))
  | _ => none

def line (s : String) : Option Item := do
  let raw := bytes s
  guard (admissible raw)
  let cs := left raw
  if cs.isEmpty || (eat "//" cs).isSome then return .trivia
  return (dynamic cs).getD (.fixed s)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

abbrev Program := List Item

def significant : Program → Program
  | [] => []
  | .trivia :: rest => significant rest
  | x :: rest => x :: significant rest

def take : List String → Program → Option Program
  | [],rest => some rest
  | expected::more,.fixed s::xs =>
    if exactLine expected (left (bytes s)) then take more xs else none
  | _::_,_ => none

end JsProof.Test262.StringReplaceMatrix
