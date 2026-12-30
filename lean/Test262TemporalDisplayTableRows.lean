import Test262TemporalDisplayTableRun

/-!
Keep substitutions in diagnostics separate from string tokens.
Only the fixed, effect-free interpolations of the current unit or
unbalanced result are admitted. Constructor arguments are parsed
from source in the order in which they are evaluated.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

abbrev Tokens := TemporalLex.Tokens

def labels : List String :=
  ["smallestUnit: \"${smallestUnit}\" overrides fractionalSecondDigits`",
   "${unbalancedAuto} should not be balanced with no arguments`",
   "${unbalancedAuto} should not be balanced with fractionalSecondDigits: 9`",
   "${unbalancedAuto} should not be balanced with smallestUnit: nanoseconds`"]

def searchLabel (cs : List Char) (i : Nat) : List String → Option (Nat × List Char)
  | [] => none
  | s::rest =>
    let prefixChars := bytes s
    if cs.take prefixChars.length = prefixChars then some (i,cs.drop prefixChars.length)
    else searchLabel cs (i+1) rest

def label (cs : List Char) := searchLabel cs 0 labels

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith label (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported display table token"

def decl (ts : Tokens) : Option (Decl × Tokens) := do
  let (name,t) ← TemporalFractionalDigits.receiver (← take [.word "const"] ts)
  let (input,t) ← TemporalConstruct.construct (← take [.eq] t)
  return ((name,input),← take [.semi] t)

def declarations (ts : Tokens) : Option (List Decl × Tokens) := do
  if let some (a,t) := decl ts then
    if let some (b,t) := decl t then return ([a,b],t)
    return ([a],t)
  return ([],ts)

def first (outside : List Decl) (ts : Tokens) : Option (Arg × Tokens) := do
  if let some (input,t) := TemporalConstruct.construct ts then return (.inlineInput input,t)
  if let some (name,t) := TemporalFractionalDigits.receiver ts then return (.name name,t)
  let [(name,_)] := outside | none
  let (u,t) ← string ts
  return (.unit name u,t)

def row (outside : List Decl) (ts : Tokens) : Option (Row × Tokens) := do
  let (arg,t) ← first outside (← take [.lb] ts)
  let (expected,t) ← string (← take [.comma] t)
  if let some t := take [.rb] t then return (⟨arg,expected,none⟩,t)
  let (full,t) ← string (← take [.comma] t)
  return (⟨arg,expected,some full⟩,← take [.rb] t)

def rows (outside : List Decl) : Nat → Reader (List Row)
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← row outside ts
    if let some u := take [.rb,.semi] t then return ([x],u)
    let (xs,t) ← rows outside fuel (← take [.comma] t)
    return (x::xs,t)

def table (ts : Tokens) : Option (List Decl × Family × List Row × Tokens) := do
  let (pre,t) ← declarations ts
  let t ← take [.word "const",.word "tests",.eq,.lb] t
  let (xs,t) ← rows pre 10 t
  let x::_ := xs | none
  let f ← match pre,x.arg with
    | (_,input)::_,_ | [],.inlineInput input => some input.family
    | _,_ => none
  return (pre,f,xs,t)

end JsProof.Test262.TemporalDisplayTable
