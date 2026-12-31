import Test262TemporalWallLimitSyntax

/-!
Recognize both argument positions and the four disambiguation values in source order. In the loop message, template substitution can read only its bound primitive. For duration methods keep the unit field distinct from relativeTo.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}

open TemporalLex (take Reader word string arrow endTest)
open TemporalConstruct (construct)

def throws (ts : Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] ts
  arrow t

def comparisons (ts : Tokens) : Option Program := do
  let (s,t) ← string (← take [.word "const",.word "arg",.eq] ts)
  let (x,t) ← construct (← take [.semi,.word "const",.word "instance",.eq] t)
  let head : List Runtime.Lexeme := [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "compare",.lp]
  let t ← throws (← take [.semi] t)
  let t ← endTest (← take (head ++ [.word "arg",.comma,.word "instance",.rp]) t)
  let [] ← endTest (← take (head ++ [.word "instance",.comma,.word "arg",.rp]) (← throws t)) | none
  return .compare x s

def factory (ts : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "const",.word "disambiguation",.word "of",.lb,
    .str (name .compatible),.comma,.str (name .earlier),.comma,.str (name .later),
    .comma,.str (name .reject),.rb,.rp,.lc] ts
  let head : List Runtime.Lexeme :=
    [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "from",.lp]
  let (s,t) ← string (← take head (← throws t))
  let t ← take [.comma,.lc,.word "disambiguation",.rc,.rp,.comma,
    .word (TemporalInvalid.tag 1),.rp,.semi,.rc] t
  let (y,t) ← string (← take head (← throws t))
  let [] ← take [.comma,.lc,.word "offset",.colon,.str (ascii "ignore"),.rc,.rp,.comma,
    .word (TemporalInvalid.tag 0),.rp,.semi] t | none
  return .factory s y

def relative (ts : Tokens) : Option Program := do
  let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp] ts
  let (a,t) ← construct t
  let (b,t) ← construct (← take [.comma] t)
  let (x,t) ← string (← take [.comma,.lc,.word "relativeTo",.colon] t)
  let [] ← endTest (← take [.rc,.rp] t) | none
  return .relative a (some b) .compare [] x

def instanceCall (ts : Tokens) : Option Program := do
  let (a,t) ← construct ts
  let (method,t) ← word (← take [.dot] t)
  let t ← take [.lp] t
  if let some (x,rest) := string t then
    let op ← [TemporalInvalid.Op.equals,.since,.until].find? (fun k => k.name == method)
    let [] ← endTest (← take [.rp] rest) | none
    return .member op a x
  let (m,k) ← match method with
    | "round" => some (Method.round,"largestUnit")
    | "total" => some (Method.total,"unit")
    | _ => none
  let (unit,t) ← string (← take [.lc,.word k,.colon] t)
  let (x,t) ← string (← take [.comma,.word "relativeTo",.colon] t)
  let [] ← endTest (← take [.rc,.rp] t) | none
  return .relative a none m unit x

def parse (ts : Tokens) : Option Program := do
  if let some t := throws ts then return ← relative t <|> instanceCall t
  comparisons ts <|> factory ts

end JsProof.Test262.TemporalWallLimit
